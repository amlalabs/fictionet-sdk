//! What a router reads of a packet.

use fictionet_core::Address;
use fictionet_proto_ip::icmp;
use fictionet_proto_ip::ip::{Direction, protocol};
use fictionet_proto_ip::{ipv4, ipv6};

use crate::kinds::{is_link_local, is_unicast, is_v4};
use crate::options::{self, quad};

/// A packet whose header holds, but for its options.
pub struct Seen<'a> {
    /// The packet, without what the link put after it.
    pub octets: &'a [u8],
    /// Its Source Address.
    pub source: Address,
    /// Its Destination Address.
    pub destination: Address,
    /// Its TTL or Hop Limit.
    pub hops: u8,
    /// Whether it has no IPv4 options.
    pub is_plain: bool,
    /// Which octet of its IPv4 options is wrong, if one is.
    pub fault: Option<u8>,
}

/// The packet at the front of `bytes`, of the version its first octet says.
/// The padding a link put after it is left out (RFC 1812 section 5.2.2, RFC
/// 8200 section 3).
pub fn read(bytes: &[u8]) -> Option<Seen<'_>> {
    if bytes.is_empty() {
        return None;
    }
    match bytes[0] >> 4 {
        4 => read4(bytes),
        6 => read6(bytes),
        _ => None,
    }
}

fn read4(bytes: &[u8]) -> Option<Seen<'_>> {
    match ipv4::decode(bytes, Direction::Receive) {
        Ok(_) | Err(ipv4::Error::Option) => {}
        Err(_) => return None,
    }
    let total = u16::from_be_bytes([bytes[2], bytes[3]]) as usize;
    let header = header4(bytes);
    Some(Seen {
        octets: &bytes[..total],
        source: Address::V4(quad(bytes, 12)),
        destination: Address::V4(quad(bytes, 16)),
        hops: bytes[8],
        is_plain: header.len() == ipv4::HEADER_MIN,
        fault: options::fault(header),
    })
}

/// No jumbogram is one (RFC 2675 section 3).
fn read6(bytes: &[u8]) -> Option<Seen<'_>> {
    let Some(h) = ipv6::fixed(bytes) else {
        return None;
    };
    let len = ipv6::HEADER + h.payload_length as usize;
    if (len > bytes.len()) | ((h.payload_length == 0) & (h.next_header == 0)) {
        return None;
    }
    Some(Seen {
        octets: &bytes[..len],
        source: Address::v6(h.source),
        destination: Address::v6(h.destination),
        hops: h.hop_limit,
        is_plain: true,
        fault: None,
    })
}

/// Whether an ICMP error may be sent about the packet `seen`: it is no ICMP
/// error itself, no later fragment, and from one machine to one machine (RFC
/// 1812 section 4.3.2.7, RFC 4443 section 2.4 (e)). None goes to an IPv4
/// link-local address, whose packets a router drops (RFC 3927 section 7).
pub fn may_be_told(seen: &Seen<'_>) -> bool {
    if !is_unicast(seen.source) | !is_unicast(seen.destination) {
        return false;
    }
    if is_v4(seen.source) & is_link_local(seen.source) {
        return false;
    }
    let p = seen.octets;
    match seen.source {
        Address::V4(_) => {
            let later = u16::from_be_bytes([p[6], p[7]]) & 0x1fff != 0;
            let error = p[9] == protocol::ICMP && !asks_or_answers(&p[ipv4_header_len(p)..]);
            !later & !error
        }
        Address::V6(_) => !ipv6::carries_icmp6_error_or_redirect(p),
    }
}

/// Whether the `ICMPv4` message `bytes` is a question or an answer, by its type
/// alone (RFC 792): only those may have an error sent about them. The errors
/// may not (RFC 1812 section 4.3.2.7), and for a type that is not known Linux
/// sends none either.
const fn asks_or_answers(bytes: &[u8]) -> bool {
    !bytes.is_empty() && matches!(bytes[0], 0 | 8 | 13..=18)
}

/// The length of the header of the IPv4 packet `p`.
pub const fn ipv4_header_len(p: &[u8]) -> usize {
    ((p[0] & 15) as usize) * 4
}

/// Whether the packet `seen` is a whole echo request with a good checksum
/// and neither options nor extension headers.
pub fn is_echo_request(seen: &Seen<'_>) -> bool {
    let p = seen.octets;
    match (seen.source, seen.destination) {
        (Address::V4(_), _) => {
            let whole = u16::from_be_bytes([p[6] & 0x3f, p[7]]) == 0;
            let is_icmp = p[9] == protocol::ICMP;
            seen.is_plain
                && whole
                && is_icmp
                && matches!(
                    icmp::read_v4(&p[ipv4::HEADER_MIN..]),
                    Ok(icmp::Header {
                        message: icmp::Message::V4EchoRequest { .. },
                        ..
                    })
                )
        }
        (Address::V6(from), Address::V6(to)) => {
            let from = u128::from_be_bytes(from);
            let to = u128::from_be_bytes(to);
            p[6] == ipv6::ICMPV6
                && matches!(
                    icmp::read_v6(from, to, &p[ipv6::HEADER..]),
                    Ok(icmp::Header {
                        message: icmp::Message::V6EchoRequest { .. },
                        ..
                    })
                )
        }
        _ => false,
    }
}

/// Whether the packet `p` may be cut: IPv4 without Don't Fragment.
pub const fn may_be_cut(p: &[u8]) -> bool {
    (p[0] >> 4 == 4) & (p[6] & 0x40 == 0)
}

/// The IPv4 options of the packet `p`, with the header before them.
pub fn header4(p: &[u8]) -> &[u8] {
    &p[..ipv4_header_len(p)]
}
