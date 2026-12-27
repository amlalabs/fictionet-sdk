//! The ICMP messages a router sends about a packet that came in.

use fictionet_codec::emit::Emit;
use fictionet_core::Address;
use fictionet_proto_ip::icmp::{self, Message, NextHopMtu};
use fictionet_proto_ip::ip::protocol;
use fictionet_proto_ip::{ipv4, ipv6};
use fictionet_proto_link::ndp;

use crate::options::quad;

/// The TTL and Hop Limit of the errors.
const HOPS: u8 = 64;
/// The longest IPv4 error (RFC 1812 section 4.3.2.3).
const LONGEST4: usize = 576;
/// The longest `ICMPv6` message about a packet (RFC 4443 section 2.4 (c)).
const LONGEST6: usize = 1280;
/// The octets of an ICMP error before what it quotes.
const ERROR: usize = 8;
/// The octets of an IPv6 Redirect before its options.
const REDIRECT: usize = 40;
/// The octets of a Redirected Header option before what it quotes, and all of
/// a Target Link-Layer Address option.
const OPTION: usize = 8;

/// What the sender of a packet hears.
#[derive(Clone, Copy)]
pub enum Report {
    /// No route covers its destination.
    NoRoute,
    /// Its TTL or Hop Limit is used up.
    OutOfHops,
    /// Its next hop does not answer.
    NoAnswer,
    /// Its source address is good on its own link only.
    StaysOnLink,
    /// The next link takes this many octets, and it may not be cut.
    TooBig(u32),
    /// The next address of its source route can't be reached as it asks.
    RouteFailed,
    /// This octet of its header is wrong.
    Wrong(u8),
    /// Its strict source route does not lead through this router.
    OffRoute,
    /// A rule refused it.
    Refused,
    /// This neighbor is a better first hop.
    Redirect(Neighbor),
}

/// A neighbor, with its hardware address if the router knows it.
#[derive(Clone, Copy)]
pub struct Neighbor {
    pub address: Address,
    pub hardware: Option<[u8; 6]>,
}

const fn unreachable4(code: u8) -> Message {
    Message::V4DestinationUnreachable {
        code,
        next_hop_mtu: NextHopMtu::Unused,
    }
}

/// The ICMP message for `report` (RFC 1812 section 5.2.7).
const fn message4(report: Report) -> Message {
    match report {
        Report::NoAnswer => unreachable4(1),
        Report::OutOfHops => Message::V4TimeExceeded { code: 0 },
        Report::TooBig(mtu) => Message::V4DestinationUnreachable {
            code: 4,
            next_hop_mtu: NextHopMtu::Mtu(if mtu > 0xffff { 0xffff } else { mtu as u16 }),
        },
        Report::RouteFailed => unreachable4(5),
        Report::Refused => unreachable4(13),
        Report::OffRoute => Message::V4ParameterProblem {
            code: 0,
            pointer: 16,
        },
        Report::Wrong(pointer) => Message::V4ParameterProblem { code: 0, pointer },
        Report::Redirect(Neighbor {
            address: Address::V4(gateway),
            ..
        }) => Message::V4Redirect { code: 1, gateway },
        _ => unreachable4(0),
    }
}

/// The `ICMPv6` error for `report` (RFC 4443 section 3).
const fn message6(report: Report) -> Message {
    match report {
        Report::Refused => Message::V6DestinationUnreachable { code: 1 },
        Report::StaysOnLink => Message::V6DestinationUnreachable { code: 2 },
        Report::NoAnswer => Message::V6DestinationUnreachable { code: 3 },
        Report::OutOfHops => Message::V6TimeExceeded { code: 0 },
        Report::TooBig(mtu) => Message::V6PacketTooBig { mtu },
        _ => Message::V6DestinationUnreachable { code: 0 },
    }
}

/// How many octets of a packet of `len` go into `room`.
const fn quoted(len: usize, room: usize) -> usize {
    if len < room { len } else { room }
}

/// The length of a message that is there.
const fn written(is_there: bool, len: usize) -> Option<usize> {
    if is_there { Some(len) } else { None }
}

/// Room for a message about a packet.
pub type Buffer = [u8; LONGEST6];

/// Room with nothing in it.
pub const NOTHING: Buffer = [0; LONGEST6];

/// Writes the packet that carries `report` about the packet `octets` into
/// the front of `out`, from the address `from` to that packet's source `to`,
/// and gives its length: on a link that takes `mtu` octets, and with this
/// `identification`, for IPv4. `None` when there is no such message.
pub fn write(
    octets: &[u8],
    report: Report,
    ends: (Address, Address),
    mtu: usize,
    identification: u16,
    out: &mut Buffer,
) -> Option<usize> {
    match ends {
        (Address::V4(from), Address::V4(to)) => {
            let before = ipv4::HEADER_MIN + ERROR;
            let longest = quoted(mtu, LONGEST4);
            let len = before + quoted(octets.len(), longest.saturating_sub(before));
            let ends = (u32::from_be_bytes(from), u32::from_be_bytes(to));
            written(
                write4(octets, report, ends, identification, &mut out[..len]),
                len,
            )
        }
        (Address::V6(from), Address::V6(to)) => {
            let from = u128::from_be_bytes(from);
            let to = u128::from_be_bytes(to);
            if let Report::Redirect(better) = report {
                let link = if better.hardware.is_some() { OPTION } else { 0 };
                let before = ipv6::HEADER + REDIRECT + link + OPTION;
                let len = before + (quoted(octets.len(), LONGEST6 - before) & !7);
                return written(
                    write_redirect(octets, better, from, to, &mut out[..len]),
                    len,
                );
            }
            let before = ipv6::HEADER + ERROR;
            let len = before + quoted(octets.len(), LONGEST6 - before);
            written(write6(octets, report, from, to, &mut out[..len]), len)
        }
        _ => None,
    }
}

/// An ICMP message about the IPv4 packet `octets`: with its type of service
/// at the precedence of network control, as Linux sends it (RFC 1812 section
/// 4.3.2.5).
fn write4(
    octets: &[u8],
    report: Report,
    (source, destination): (u32, u32),
    identification: u16,
    out: &mut [u8],
) -> bool {
    let quote = &octets[..out.len() - ipv4::HEADER_MIN - ERROR];
    let body = &mut out[ipv4::HEADER_MIN..];
    let Ok(_) = icmp::encode_v4(message4(report), quote, body) else {
        return false;
    };
    ipv4::write(
        out,
        &ipv4::Outgoing {
            tos: (octets[1] & 0x1e) | 0xc0,
            identification,
            dont_fragment: false,
            ttl: HOPS,
            protocol: protocol::ICMP,
            source,
            destination,
        },
    )
}

/// An `ICMPv6` error about the IPv6 packet `octets`.
fn write6(octets: &[u8], report: Report, from: u128, to: u128, out: &mut [u8]) -> bool {
    let quote = &octets[..out.len() - ipv6::HEADER - ERROR];
    let body = &mut out[ipv6::HEADER..];
    let Ok(_) = icmp::encode_v6(from, to, message6(report), quote, body) else {
        return false;
    };
    ipv6::write(out, &outgoing(from, to, HOPS))
}

/// A Neighbor Discovery Redirect to `better` about the IPv6 packet `octets`,
/// quoted in a Redirected Header option, after the hardware address if that is
/// known (RFC 4861 sections 4.5, 4.6.1 and 4.6.3).
fn write_redirect(octets: &[u8], better: Neighbor, from: u128, to: u128, out: &mut [u8]) -> bool {
    let Address::V6(target) = better.address else {
        return false;
    };
    let Some(about) = ipv6::fixed(octets) else {
        return false;
    };
    let redirect = ndp::Header::Redirect {
        target: u128::from_be_bytes(target),
        destination: about.destination,
    };
    let mut options = [0; LONGEST6 - ipv6::HEADER - REDIRECT];
    let len = out.len() - ipv6::HEADER - REDIRECT;
    let at = if let Some(hardware) = better.hardware {
        options[0] = ndp::option::TARGET_LINK_LAYER;
        options[1] = 1;
        options[2..OPTION].copy_from_slice(&hardware);
        OPTION
    } else {
        0
    };
    options[at] = ndp::option::REDIRECTED_HEADER;
    options[at + 1] = ((len - at) / 8) as u8;
    options[at + OPTION..len].copy_from_slice(&octets[..len - at - OPTION]);
    let envelope = ndp::Envelope {
        source: from,
        destination: to,
        hop_limit: ndp::HOP_LIMIT,
        extension_length: 0,
        security_overhead: 0,
        checksum_destination: None,
    };
    let Ok(mut message) = ndp::PutMessage::new(envelope, redirect, &options[..len]) else {
        return false;
    };
    let _ = message.emit(&mut out[ipv6::HEADER..]);
    ipv6::write(out, &outgoing(from, to, ndp::HOP_LIMIT))
}

const fn outgoing(source: u128, destination: u128, hop_limit: u8) -> ipv6::Outgoing {
    ipv6::Outgoing {
        traffic_class: 0,
        flow_label: 0,
        next_header: ipv6::ICMPV6,
        hop_limit,
        source,
        destination,
    }
}

/// Turns the echo request `p`, which has neither options nor extension
/// headers, into its reply from `me` in place: the identifier, number and data
/// stay (RFC 792, RFC 4443 section 4.2), and the type of service or traffic
/// class, as Linux keeps it.
pub fn answer_echo(p: &mut [u8], me: Address, identification: u16) {
    if let Address::V4(me) = me {
        let reply = ipv4::Outgoing {
            tos: p[1],
            identification,
            dont_fragment: false,
            ttl: HOPS,
            protocol: protocol::ICMP,
            source: u32::from_be_bytes(me),
            destination: u32::from_be_bytes(quad(p, 12)),
        };
        let _ = ipv4::write(p, &reply);
        let message = &mut p[ipv4::HEADER_MIN..];
        message[0] = 0;
        message[1] = 0;
        let _ = icmp::seal4(message);
        return;
    }
    let (Address::V6(me), Some(h)) = (me, ipv6::fixed(p)) else {
        return;
    };
    let me = u128::from_be_bytes(me);
    let reply = ipv6::Outgoing {
        traffic_class: (p[0] << 4) | (p[1] >> 4),
        ..outgoing(me, h.source, HOPS)
    };
    let _ = ipv6::write(p, &reply);
    let message = &mut p[ipv6::HEADER..];
    message[0] = 129;
    message[1] = 0;
    let _ = icmp::seal6(me, h.source, message);
}
