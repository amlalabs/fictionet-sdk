//! IP headers: reading, checking and building them, and the Internet
//! checksum.
//!
//! - [`Header`] reads an IPv4 or IPv6 header with every length checked.
//!   [`Header::check`] also checks IPv6 extension headers as a host must
//!   (RFC 8200). One walker reads the extension headers for every reader, so
//!   they all agree on the upper-layer protocol.
//! - [`checksum`] is the Internet checksum, [`transport_checksum`] adds the
//!   TCP, UDP or ICMPv6 pseudo-header, and [`set_header_checksum`] redoes an
//!   IPv4 header's. [`pseudo_header_sum`] adds only the pseudo-header when
//!   a protocol chooses its own checksum coverage.
//! - [`write_header`] writes an IP header into room the caller gives.
//!   [`packet`] and [`packet_with`] put one in front of a payload.
//!   [`hop`] lowers the TTL as a router does.

use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};
use std::ops::Range;

/// IP protocol numbers, and the IPv6 extension headers this module walks.
pub mod protocol {
    /// IPv6 Hop-by-Hop Options.
    pub const HOP_BY_HOP: u8 = 0;
    /// ICMP, over IPv4.
    pub const ICMP: u8 = 1;
    /// TCP.
    pub const TCP: u8 = 6;
    /// UDP.
    pub const UDP: u8 = 17;
    /// IPv6 Routing header.
    pub const ROUTING: u8 = 43;
    /// IPv6 Fragment header.
    pub const FRAGMENT: u8 = 44;
    /// The Authentication header (IPsec AH).
    pub const AUTH: u8 = 51;
    /// ICMPv6.
    pub const ICMPV6: u8 = 58;
    /// IPv6 "no next header".
    pub const NONE: u8 = 59;
    /// IPv6 Destination Options.
    pub const DEST_OPTIONS: u8 = 60;
}

/// The IP version of a packet, from the top four bits of its first byte:
/// 4 or 6 for an IP packet. `None` for an empty packet.
#[inline]
pub fn version(packet: &[u8]) -> Option<u8> {
    packet.first().map(|b| b >> 4)
}

/// The source address of an IPv4 or IPv6 packet, if its fixed header is
/// there.
#[inline]
pub fn source(packet: &[u8]) -> Option<IpAddr> {
    address(packet, 12, 8)
}

/// The destination address of an IPv4 or IPv6 packet, if its fixed header
/// is there.
#[inline]
pub fn destination(packet: &[u8]) -> Option<IpAddr> {
    address(packet, 16, 24)
}

/// The address at byte `v4` of an IPv4 header or `v6` of an IPv6 one.
#[inline]
fn address(packet: &[u8], v4: usize, v6: usize) -> Option<IpAddr> {
    match version(packet)? {
        4 => Some(IpAddr::V4(
            <[u8; 4]>::try_from(packet.get(v4..v4 + 4)?).ok()?.into(),
        )),
        6 if packet.len() >= 40 => Some(IpAddr::V6(
            <[u8; 16]>::try_from(&packet[v6..v6 + 16]).ok()?.into(),
        )),
        _ => None,
    }
}

/// A checked view of an IPv4 or IPv6 header: what a filter, a router or a
/// transport needs to decide where a packet goes.
///
/// Every reader checks lengths, since the agent can send any bytes it
/// likes. For IPv6, one walk over the extension headers finds the
/// upper-layer protocol, for every reader here: Hop-by-Hop Options,
/// Routing, Destination Options, Authentication and Fragment are extension
/// headers, and anything else, such as the mobility header, is the
/// upper-layer protocol, as it is to the world's stack.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Header {
    /// The source address.
    pub src: IpAddr,
    /// The destination address.
    pub dst: IpAddr,
    /// The upper-layer protocol: [`protocol::TCP`], [`protocol::UDP`],
    /// [`protocol::ICMP`] or [`protocol::ICMPV6`], for example. For IPv6,
    /// the protocol after the extension headers, or [`protocol::NONE`] when
    /// [`Header::parse_truncated`] found them cut short. In a fragment after
    /// the first, what its fragment header names.
    pub protocol: u8,
    /// Where the upper-layer header starts and the packet ends, as byte
    /// offsets into the packet. The end is cut to the bytes present.
    pub payload: Range<usize>,
    /// The packet's length as its header gives it: the IPv4 total length,
    /// or 40 plus the IPv6 payload length. More than the bytes present
    /// only in a header read with [`Header::parse_truncated`] from a
    /// packet cut short.
    pub length: usize,
    /// The fragment this packet is, if it is one.
    pub fragment: Option<Fragment>,
}

/// One fragment of a larger packet: the fragment fields of an IPv4 header,
/// or an IPv6 Fragment header.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fragment {
    /// The identification shared by the fragments of one packet: 16 bits
    /// for IPv4, 32 for IPv6.
    pub id: u32,
    /// The fragment's offset in its packet, in bytes. Only the first
    /// fragment, at offset 0, carries the upper-layer header.
    pub offset: usize,
    /// Whether more fragments follow.
    pub more: bool,
}

impl Fragment {
    /// Whether this fragment is the whole packet: offset 0 and no more to
    /// come (an atomic fragment, RFC 6946).
    #[inline]
    pub fn is_atomic(&self) -> bool {
        self.offset == 0 && !self.more
    }
}

/// Why a host must not take in an IPv6 packet, from [`Header::check`], and
/// what RFC 8200 says to do about it. An IPv4 packet or an IPv6 packet that
/// cannot be read at all is [`Reject::Discard`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reject {
    /// Drop the packet without an answer: it is not a whole IP packet, a
    /// header runs past it, an option's length runs past its header, or an
    /// option's action bits say to discard it silently.
    Discard,
    /// Drop the packet and answer with ICMPv6 Parameter Problem (type 4)
    /// with this code; the network's `parameter_problem` builds the answer. `pointer`
    /// is the offset, from the start of the IPv6 header, of the byte at
    /// fault.
    Problem {
        /// The Parameter Problem code: 0 for an erroneous header field, 1
        /// for an unrecognized next header, 2 for an unrecognized option, 3
        /// for a first fragment that does not hold the whole chain.
        code: u8,
        /// The offset of the byte at fault.
        pointer: u32,
    },
}

impl Header {
    /// Reads the header of a whole packet, whose length fields fit the
    /// bytes present. `None` if it is not IPv4 or IPv6, or is cut short.
    /// Walks IPv6 Hop-by-Hop Options, Destination Options, Routing,
    /// Fragment and Authentication headers. The walk stops after a
    /// non-first fragment or at any other next-header value, including
    /// ESP. It checks header lengths but not their contents. An extension
    /// cut short leaves no upper-layer protocol. See [`Header::check`]
    /// for validation.
    #[inline]
    pub fn parse(packet: &[u8]) -> Option<Header> {
        Header::read(packet, false)
    }

    /// Reads a header that may be followed by fewer bytes than its length
    /// field says, as the copy of a packet inside an ICMP error is, or a
    /// packet a world logs without trusting. Walks the same IPv6 extension
    /// headers as [`Header::parse`], stopping at an incomplete header.
    #[inline]
    pub fn parse_truncated(packet: &[u8]) -> Option<Header> {
        Header::read(packet, true)
    }

    /// Reads the header of a whole packet as a host that is its
    /// destination takes it in, fragment or not. An IPv4 header with a
    /// wrong checksum discards the packet (RFC 1122, section 3.2.1.2), and
    /// so does an IPv4 source that is the limited broadcast address or a
    /// multicast address (section 3.2.1.3).
    /// IPv6 extension headers are checked as RFC 8200 asks (sections 4.1
    /// to 4.6):
    ///
    /// - Hop-by-Hop Options may only come first. Anywhere else, it is
    ///   answered with Parameter Problem code 1, pointing at the "next
    ///   header" byte that names it.
    /// - In Hop-by-Hop and Destination Options, Pad1 and PadN are skipped.
    ///   Any other option is unknown, and its two high bits decide: 00 skip
    ///   it, 01 discard the packet, 10 and 11 discard it and answer with
    ///   Parameter Problem code 2, pointing at the option. (RFC 8200
    ///   answers 10, but not 11, even to a multicast address.
    ///   the network's `parameter_problem` answers neither, as it has no address of its
    ///   own to answer from.)
    /// - A Routing header with Segments Left 0 is skipped. Any other is
    ///   answered with Parameter Problem code 0, pointing at its Routing
    ///   Type: a host here forwards no source-routed packets.
    /// - A Fragment header is noted. In a fragment after the first, the
    ///   walk stops there. A second Fragment header discards the packet: no
    ///   stack puts a fragment inside a fragment.
    /// - The Authentication header is read past and asks nothing more: the
    ///   world runs no IPsec, so it checks none.
    /// - Anything else, including ESP and "no next header", is the
    ///   upper-layer protocol.
    ///
    /// A first fragment (offset 0, more to come) must hold the whole chain
    /// and the upper-layer header: 20 bytes of TCP, 8 of UDP, 4 of ICMPv6
    /// (RFC 7112). One that does not is answered with Parameter Problem
    /// code 3, pointer 0. Any other header that runs past the packet
    /// discards it, and so does a packet that is not a whole IP packet.
    pub fn check(packet: &[u8]) -> Result<Header, Reject> {
        match version(packet) {
            Some(4) => v4_checked(packet).ok_or(Reject::Discard),
            Some(6) => Ok(v6(packet, &chain6(packet, Walk::Check)?)),
            _ => Err(Reject::Discard),
        }
    }

    /// Reads the header of a whole packet that a host would take in, as
    /// [`Header::check`] does, and that is not a fragment. This is what the
    /// TCP and UDP endpoints read.
    #[inline]
    pub fn parse_whole(packet: &[u8]) -> Option<Header> {
        Header::check(packet).ok().filter(|h| h.fragment.is_none())
    }

    /// The upper-layer bytes of `packet`, which this header was read from.
    #[inline]
    pub fn payload<'a>(&self, packet: &'a [u8]) -> &'a [u8] {
        packet.get(self.payload.clone()).unwrap_or_default()
    }

    /// The destination port of a TCP or UDP packet, which this header was
    /// read from. `None` for other protocols, for a fragment after the
    /// first, and when the port's bytes are not there.
    pub fn dst_port(&self, packet: &[u8]) -> Option<u16> {
        if self.fragment.is_some_and(|f| f.offset != 0)
            || !matches!(self.protocol, protocol::TCP | protocol::UDP)
        {
            return None;
        }
        let t = self.payload(packet);
        (t.len() >= 4).then(|| u16::from_be_bytes([t[2], t[3]]))
    }

    #[inline]
    fn read(packet: &[u8], truncated: bool) -> Option<Header> {
        match version(packet)? {
            4 => v4(packet, truncated),
            6 => Some(v6(packet, &chain6(packet, Walk::Read { truncated }).ok()?)),
            _ => None,
        }
    }
}

/// Reads an IPv4 header. With `truncated`, the packet may be cut short (as
/// the copy inside an ICMP error is), and only the header must be whole.
#[inline]
fn v4(bytes: &[u8], truncated: bool) -> Option<Header> {
    if bytes.len() < 20 || bytes[0] >> 4 != 4 {
        return None;
    }
    let ihl = (bytes[0] & 0x0f) as usize * 4;
    let total = u16::from_be_bytes([bytes[2], bytes[3]]) as usize;
    if ihl < 20 || bytes.len() < ihl || total < ihl || (!truncated && total > bytes.len()) {
        return None;
    }
    let flags = u16::from_be_bytes([bytes[6], bytes[7]]);
    let fragment = (flags & 0x3fff != 0).then(|| Fragment {
        id: u16::from_be_bytes([bytes[4], bytes[5]]).into(),
        offset: (flags & 0x1fff) as usize * 8,
        more: flags & 0x2000 != 0,
    });
    Some(Header {
        src: IpAddr::V4(<[u8; 4]>::try_from(&bytes[12..16]).ok()?.into()),
        dst: IpAddr::V4(<[u8; 4]>::try_from(&bytes[16..20]).ok()?.into()),
        protocol: bytes[9],
        payload: ihl..total.min(bytes.len()),
        length: total,
        fragment,
    })
}

/// Reads the IPv4 header of a whole packet as a host takes it in: one
/// with a wrong header checksum is discarded (RFC 1122, section 3.2.1.2),
/// and so is one from the limited broadcast address or a multicast
/// address, which no datagram may come from (section 3.2.1.3). A
/// directed broadcast source is not caught here: the reader does not know
/// the subnet.
#[inline]
fn v4_checked(bytes: &[u8]) -> Option<Header> {
    let h = v4(bytes, false)?;
    let IpAddr::V4(src) = h.src else {
        return None;
    };
    (checksum(&bytes[..h.payload.start]) == 0 && !src.is_broadcast() && !src.is_multicast())
        .then_some(h)
}

/// The header of an IPv6 packet whose chain [`chain6`] walked.
#[inline]
fn v6(bytes: &[u8], chain: &Chain) -> Header {
    let fragment = chain.frag.map(|(at, _)| {
        let f = &bytes[at..at + 8];
        let off_m = u16::from_be_bytes([f[2], f[3]]);
        Fragment {
            id: u32::from_be_bytes([f[4], f[5], f[6], f[7]]),
            offset: (off_m & 0xfff8) as usize,
            more: off_m & 1 != 0,
        }
    });
    let addr = |at: usize| {
        IpAddr::V6(
            <[u8; 16]>::try_from(&bytes[at..at + 16])
                .expect("a whole IPv6 header")
                .into(),
        )
    };
    Header {
        src: addr(8),
        dst: addr(24),
        protocol: chain.proto,
        payload: chain.upper..chain.end,
        length: chain.length,
        fragment,
    }
}

// The IPv6 extension-header chain (RFC 8200, section 4)

/// How [`chain6`] walks a chain.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Walk {
    /// Find the upper-layer protocol and check nothing else. With
    /// `truncated`, the packet may be shorter than its length field says,
    /// and a chain that runs past the bytes present gives
    /// [`protocol::NONE`].
    Read { truncated: bool },
    /// As a host takes the packet in: see [`Header::check`].
    Check,
}

/// An IPv6 packet's extension-header chain, walked by [`chain6`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Chain {
    /// The upper-layer protocol. For a fragment after the first, this is
    /// what its fragment header names, since the headers after it are in
    /// the first fragment.
    proto: u8,
    /// Where the upper-layer header starts.
    upper: usize,
    /// Where the "next header" byte that names `proto` is: 6 when there
    /// are no extension headers.
    proto_at: usize,
    /// The first fragment header, if any: where it starts, and where the
    /// "next header" byte that names it is.
    frag: Option<(usize, usize)>,
    /// The packet's length, from its payload length field, cut to the
    /// bytes present.
    end: usize,
    /// The packet's length, from its payload length field, not cut.
    length: usize,
}

/// Walks the extension-header chain of an IPv6 packet: the one walker
/// behind every reader in this module. [`Walk::Check`] checks it as
/// [`Header::check`] says. [`Walk::Read`] walks the same headers and checks
/// only that they fit.
fn chain6(bytes: &[u8], walk: Walk) -> Result<Chain, Reject> {
    use Reject::{Discard, Problem};
    use protocol::{AUTH, DEST_OPTIONS, FRAGMENT, HOP_BY_HOP, ROUTING};
    if bytes.len() < 40 || bytes[0] >> 4 != 6 {
        return Err(Discard);
    }
    let check = walk == Walk::Check;
    let length = 40 + u16::from_be_bytes([bytes[4], bytes[5]]) as usize;
    if length > bytes.len() && walk != (Walk::Read { truncated: true }) {
        return Err(Discard);
    }
    let end = length.min(bytes.len());
    // A first fragment: offset 0, more to come.
    let first = |frag: Option<(usize, usize)>| {
        frag.is_some_and(|(at, _): (usize, usize)| {
            u16::from_be_bytes([bytes[at + 2], bytes[at + 3]]) & 0xfff9 == 1
        })
    };
    let mut next = bytes[6];
    let mut next_at = 6;
    let mut at = 40;
    let mut frag = None;
    loop {
        if check && next == HOP_BY_HOP && next_at != 6 {
            return Err(Problem {
                code: 1,
                pointer: next_at as u32,
            });
        }
        // The header's length, for the headers that say it.
        let len = match next {
            HOP_BY_HOP | DEST_OPTIONS | ROUTING => bytes.get(at + 1).map(|l| (*l as usize + 1) * 8),
            // Its length is in 4-byte units, not counting the first two.
            AUTH => bytes.get(at + 1).map(|l| (*l as usize + 2) * 4),
            FRAGMENT => Some(8),
            _ => break,
        };
        let Some(len) = len.filter(|len| at + len <= end) else {
            // The header runs past the packet.
            if check {
                return Err(if first(frag) && next != FRAGMENT {
                    Problem {
                        code: 3,
                        pointer: 0,
                    }
                } else {
                    Discard
                });
            }
            return Ok(Chain {
                proto: protocol::NONE,
                upper: at.min(end),
                proto_at: next_at,
                frag,
                end,
                length,
            });
        };
        match next {
            HOP_BY_HOP | DEST_OPTIONS if check => check_options(&bytes[at..at + len], at)?,
            ROUTING if check && bytes[at + 3] != 0 => {
                return Err(Problem {
                    code: 0,
                    pointer: (at + 2) as u32,
                });
            }
            FRAGMENT => {
                if frag.is_some() {
                    if check {
                        return Err(Discard);
                    }
                } else {
                    frag = Some((at, next_at));
                }
            }
            _ => {}
        }
        // Only the first fragment carries the headers after a fragment
        // header.
        let later =
            next == FRAGMENT && u16::from_be_bytes([bytes[at + 2], bytes[at + 3]]) & 0xfff8 != 0;
        (next, next_at, at) = (bytes[at], at, at + len);
        if later {
            break;
        }
    }
    let need = match next {
        protocol::TCP => 20,
        protocol::UDP => 8,
        protocol::ICMPV6 => 4,
        _ => 0,
    };
    if check && first(frag) && end - at < need {
        return Err(Problem {
            code: 3,
            pointer: 0,
        });
    }
    Ok(Chain {
        proto: next,
        upper: at,
        proto_at: next_at,
        frag,
        end,
        length,
    })
}

/// Checks the options of one Hop-by-Hop or Destination Options header,
/// `header`, which starts `base` bytes into the packet.
fn check_options(header: &[u8], base: usize) -> Result<(), Reject> {
    let mut i = 2;
    while i < header.len() {
        let kind = header[i];
        // Pad1: one byte, no length.
        if kind == 0 {
            i += 1;
            continue;
        }
        if i + 2 > header.len() || i + 2 + header[i + 1] as usize > header.len() {
            return Err(Reject::Discard);
        }
        // PadN is the only other option a host here knows.
        if kind != 1 {
            let pointer = (base + i) as u32;
            match kind >> 6 {
                0 => {}
                1 => return Err(Reject::Discard),
                _ => return Err(Reject::Problem { code: 2, pointer }),
            }
        }
        i += 2 + header[i + 1] as usize;
    }
    Ok(())
}

/// A whole IPv6 packet with its extension headers checked by
/// [`Header::check`] and taken out, so the upper-layer header follows the
/// IPv6 header. `Ok(None)` if it has none to take out. A packet with a
/// Fragment header is not whole, and is discarded.
///
/// What a header asks of a host is done once the check passes: skipped
/// options and a Routing header with no segments left ask for nothing more.
/// Taking them out lets layers that read only the upper-layer header, such
/// as smoltcp's TCP, accept the packet.
pub fn strip_extension_headers(packet: &[u8]) -> Result<Option<Vec<u8>>, Reject> {
    let chain = chain6(packet, Walk::Check)?;
    if chain.frag.is_some() {
        return Err(Reject::Discard);
    }
    if chain.upper == 40 {
        return Ok(None);
    }
    let mut out = Vec::with_capacity(40 + chain.end - chain.upper);
    out.extend_from_slice(&packet[..40]);
    out.extend_from_slice(&packet[chain.upper..chain.end]);
    out[6] = chain.proto;
    out[4..6].copy_from_slice(&((chain.end - chain.upper) as u16).to_be_bytes());
    Ok(Some(out))
}

mod checksum;
pub use checksum::{checksum, fold, sum};

/// The source and destination addresses in an IP pseudo-header.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Endpoints {
    /// An IPv4 packet.
    V4 {
        /// The source address.
        source: Ipv4Addr,
        /// The destination address.
        destination: Ipv4Addr,
    },
    /// An IPv6 packet.
    V6 {
        /// The source address.
        source: Ipv6Addr,
        /// The destination address.
        destination: Ipv6Addr,
    },
}

impl Endpoints {
    /// The length of one address in this IP family:
    /// 4 for IPv4 and 16 for IPv6.
    pub fn address_len(&self) -> usize {
        match self {
            Endpoints::V4 { .. } => 4,
            Endpoints::V6 { .. } => 16,
        }
    }

    /// The endpoints of a packet from `source` to `destination`, or `None`
    /// if the two are of different families.
    pub fn new(source: IpAddr, destination: IpAddr) -> Option<Endpoints> {
        match (source, destination) {
            (IpAddr::V4(source), IpAddr::V4(destination)) => Some(Endpoints::V4 {
                source,
                destination,
            }),
            (IpAddr::V6(source), IpAddr::V6(destination)) => Some(Endpoints::V6 {
                source,
                destination,
            }),
            _ => None,
        }
    }

    /// The packet's source address.
    pub fn source(&self) -> IpAddr {
        match self {
            Endpoints::V4 { source, .. } => IpAddr::V4(*source),
            Endpoints::V6 { source, .. } => IpAddr::V6(*source),
        }
    }

    /// The packet's destination address.
    pub fn destination(&self) -> IpAddr {
        match self {
            Endpoints::V4 { destination, .. } => IpAddr::V4(*destination),
            Endpoints::V6 { destination, .. } => IpAddr::V6(*destination),
        }
    }
}

/// Adds the IP pseudo-header for `endpoints`, `protocol` and `len` to a
/// one's-complement sum. `len` is the length in bytes covered by the
/// pseudo-header, which need not equal the number of payload bytes summed.
/// Use [`sum`] for those bytes and [`fold`] to finish the checksum.
///
/// The caller chooses whether the protocol includes a pseudo-header and
/// which payload fields to sum. This function neither checks nor truncates
/// `len`: an on-wire IPv4 length must fit in 16 bits, and an IPv6 length in
/// 32 bits. Each contribution starts on a word boundary, as with [`sum`].
/// The caller must leave room in `acc` for `len + 255` plus at most
/// `2 * u32::MAX` for IPv4 or `8 * u32::MAX` for IPv6. The sum must fit in
/// `u64`.
#[inline]
pub fn pseudo_header_sum(acc: u64, endpoints: &Endpoints, protocol: u8, len: usize) -> u64 {
    let acc = match endpoints {
        Endpoints::V4 {
            source,
            destination,
        } => sum(sum(acc, &source.octets()), &destination.octets()),
        Endpoints::V6 {
            source,
            destination,
        } => sum(sum(acc, &source.octets()), &destination.octets()),
    };
    acc + protocol as u64 + len as u64
}

/// The TCP, UDP or ICMPv6 checksum of `data` over the pseudo-header for
/// `src`, `dst` and `protocol` (RFC 9293, RFC 768, RFC 8200 section 8.1).
/// Over data whose checksum field is filled in, a correct checksum gives 0.
/// Addresses of two families have no pseudo-header, and give 1, which is
/// never correct.
#[inline]
pub fn transport_checksum(src: IpAddr, dst: IpAddr, protocol: u8, data: &[u8]) -> u16 {
    let Some(endpoints) = Endpoints::new(src, dst) else {
        return 1;
    };
    fold(sum(
        pseudo_header_sum(0, &endpoints, protocol, data.len()),
        data,
    ))
}

/// Whether a UDP datagram from `src` to `dst` has a good checksum. A zero
/// checksum field means "no checksum" over IPv4. Over IPv6 it is never
/// valid (RFC 8200, section 8.1): a sender whose sum comes out as zero
/// sends `0xffff` instead. Addresses of two families have no pseudo-header,
/// and never have a good checksum.
#[inline]
pub fn udp_checksum_ok(src: IpAddr, dst: IpAddr, udp: &[u8]) -> bool {
    if udp.len() < 8 || src.is_ipv4() != dst.is_ipv4() {
        return false;
    }
    if udp[6..8] == [0, 0] {
        return src.is_ipv4();
    }
    transport_checksum(src, dst, protocol::UDP, udp) == 0
}

/// Recomputes the checksum of an IPv4 header, options included, in place.
///
/// # Panics
///
/// If `header` is shorter than 20 bytes.
#[inline]
pub fn set_header_checksum(header: &mut [u8]) {
    header[10..12].copy_from_slice(&[0, 0]);
    let c = checksum(header);
    header[10..12].copy_from_slice(&c.to_be_bytes());
}

// Building packets

/// The fields of an IP header that [`packet_with`] sets beyond the
/// addresses, the protocol and the length. The default is what
/// [`packet`] uses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fields {
    /// The TTL (IPv4) or hop limit (IPv6). 64 by default.
    pub ttl: u8,
    /// The IPv4 type of service or the IPv6 traffic class. 0 by default.
    pub tos: u8,
    /// The IPv4 identification. Unused for IPv6. 0 by default.
    pub id: u16,
    /// The IPv4 "don't fragment" flag. Unused for IPv6. Set by default.
    pub dont_fragment: bool,
}

impl Default for Fields {
    fn default() -> Fields {
        Fields {
            ttl: 64,
            tos: 0,
            id: 0,
            dont_fragment: true,
        }
    }
}

/// Builds an IP packet from `src` to `dst` around `payload`, with a TTL or
/// hop limit of 64. The IPv4 header checksum is filled in. The payload's
/// own checksum must already be done: see [`transport_checksum`].
///
/// # Panics
///
/// If `src` and `dst` are of two families, or `payload` is too long for one
/// packet.
#[inline]
pub fn packet(src: IpAddr, dst: IpAddr, protocol: u8, payload: &[u8]) -> Vec<u8> {
    packet_with(src, dst, protocol, Fields::default(), payload)
}

/// [`packet`], with the header's other `fields`.
///
/// # Panics
///
/// As [`packet`].
pub fn packet_with(
    src: IpAddr,
    dst: IpAddr,
    protocol: u8,
    fields: Fields,
    payload: &[u8],
) -> Vec<u8> {
    let header = header_len(src);
    let mut p = vec![0; header + payload.len()];
    write_header(src, dst, protocol, fields, payload.len(), &mut p[..header]);
    p[header..].copy_from_slice(payload);
    p
}

/// The length of the header [`write_header`] writes for a packet from
/// `src`: 20 bytes for IPv4, 40 for IPv6.
pub fn header_len(src: IpAddr) -> usize {
    match src {
        IpAddr::V4(_) => 20,
        IpAddr::V6(_) => 40,
    }
}

/// Writes the header [`packet_with`] puts in front of a payload of
/// `payload` bytes into `out`, which is [`header_len`] bytes long, for a
/// caller that writes the payload after it in place.
///
/// # Panics
///
/// As [`packet`], or if `out` is not the header's length.
pub fn write_header(
    src: IpAddr,
    dst: IpAddr,
    protocol: u8,
    fields: Fields,
    payload: usize,
    out: &mut [u8],
) {
    assert_eq!(out.len(), header_len(src), "room for the header alone");
    match (src, dst) {
        (IpAddr::V4(s), IpAddr::V4(d)) => {
            let total = u16::try_from(20 + payload).expect("a payload that fits one IPv4 packet");
            out[..2].copy_from_slice(&[0x45, fields.tos]);
            out[2..4].copy_from_slice(&total.to_be_bytes());
            out[4..6].copy_from_slice(&fields.id.to_be_bytes());
            out[6..12].copy_from_slice(&[
                if fields.dont_fragment { 0x40 } else { 0 },
                0,
                fields.ttl,
                protocol,
                0,
                0,
            ]);
            out[12..16].copy_from_slice(&s.octets());
            out[16..20].copy_from_slice(&d.octets());
            set_header_checksum(out);
        }
        (IpAddr::V6(s), IpAddr::V6(d)) => {
            let len = u16::try_from(payload).expect("a payload that fits one IPv6 packet");
            out[..4].copy_from_slice(&[0x60 | fields.tos >> 4, fields.tos << 4, 0, 0]);
            out[4..6].copy_from_slice(&len.to_be_bytes());
            out[6..8].copy_from_slice(&[protocol, fields.ttl]);
            out[8..24].copy_from_slice(&s.octets());
            out[24..40].copy_from_slice(&d.octets());
        }
        _ => panic!("an IP packet from {src} to {dst}: the addresses are of two families"),
    }
}

/// What a router hop did to a packet's TTL or hop limit, from [`hop`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Hop {
    /// Lowered by one: forward the packet.
    Forward,
    /// It was 0 or 1, so the packet must not be forwarded (RFC 1812
    /// 5.3.1, RFC 8200 section 3).
    Expired,
    /// Neither IPv4 nor IPv6, or too short to hold the field.
    NotIp,
}

/// Lowers the TTL (IPv4, updating the header checksum as RFC 1624 does) or
/// the hop limit (IPv6) of `packet` by one, as a router does for each hop.
/// An expired packet is left as it was.
pub fn hop(packet: &mut [u8]) -> Hop {
    match version(packet) {
        Some(4) if packet.len() >= 20 => {
            let ttl = packet[8];
            if ttl <= 1 {
                return Hop::Expired;
            }
            let old = u16::from_be_bytes([ttl, packet[9]]);
            let new = u16::from_be_bytes([ttl - 1, packet[9]]);
            packet[8] = ttl - 1;
            // HC' = ~(~HC + ~m + m')
            let hc = u16::from_be_bytes([packet[10], packet[11]]);
            let c = checksum::update(hc, old, new);
            packet[10..12].copy_from_slice(&c.to_be_bytes());
            Hop::Forward
        }
        Some(6) if packet.len() >= 40 => {
            if packet[7] <= 1 {
                return Hop::Expired;
            }
            packet[7] -= 1;
            Hop::Forward
        }
        _ => Hop::NotIp,
    }
}

/// How a connection's bytes travel.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Transport {
    /// A byte stream: TCP, or TLS over it.
    #[default]
    Tcp,
    /// Datagrams: UDP.
    Udp,
}

impl Transport {
    /// `tcp` or `udp`.
    pub fn as_str(self) -> &'static str {
        match self {
            Transport::Tcp => "tcp",
            Transport::Udp => "udp",
        }
    }
}
