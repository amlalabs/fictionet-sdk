//! A reply's frame (RFC 2131 Table 3, RFC 6842 section 3), its control
//! options, its encoding through the codec (requested options in the
//! client's order, RFC 2132 sections 3.3 and 9.8), and its route (RFC 2131
//! section 4.1, `ReplyDestOk`).

use core::net::Ipv4Addr;

use fictionet_proto_dhcp::dhcp;

use super::budget::REPLY_BYTES_MAX;
use super::config::{Config, octets};
use super::request::Request;
use super::select::Draft;
use super::{Dest, Link};
use crate::Duration;

/// The message a reply is (`ServerSend`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Answer {
    /// A DHCPOFFER to a DHCPDISCOVER.
    Offer,
    /// A DHCPACK to a DHCPREQUEST.
    Ack,
    /// A DHCPACK to a DHCPINFORM.
    Inform,
    /// A DHCPNAK to a DHCPREQUEST.
    Nak,
}

/// The message type octet of `answer` (RFC 2132 section 9.6).
const fn type_octet(answer: Answer) -> u8 {
    match answer {
        Answer::Offer => 2,
        Answer::Ack | Answer::Inform => 5,
        Answer::Nak => 6,
    }
}

/// The octets of `a`, big-endian.
pub(super) const fn word_octets(a: u32) -> [u8; 4] {
    [(a >> 24) as u8, (a >> 16) as u8, (a >> 8) as u8, a as u8]
}

/// The lease time option value of `d`: 0xffffffff for infinity (RFC 2131
/// section 3.3).
pub(super) const fn duration_octets(d: Duration) -> [u8; 4] {
    match d {
        Duration::Seconds(n) => word_octets(n),
        Duration::Infinity => [255, 255, 255, 255],
    }
}

/// The message type (53) and the server identifier (54, the server's own
/// address, RFC 2131 section 4.1).
pub(super) fn controls(draft: &mut Draft, answer: Answer, own: u32) -> bool {
    if !draft.push(53, &[type_octet(answer)]) {
        return false;
    }
    draft.push(54, &word_octets(own))
}

/// The client identifier, unaltered (RFC 6842 section 3), and the message
/// option: "NAK" in a DHCPNAK, "OK" otherwise (RFC 2131 Table 3).
pub(super) fn closing(draft: &mut Draft, request: &Request, joined: &[u8], answer: Answer) -> bool {
    if request.client_id.present {
        if !draft.push(61, request.client_id.value(joined)) {
            return false;
        }
    }
    if matches!(answer, Answer::Nak) {
        let nak: [u8; 3] = [78, 65, 75]; // "NAK"
        draft.push(56, &nak)
    } else {
        let ok: [u8; 2] = [79, 75]; // "OK"
        draft.push(56, &ok)
    }
}

/// 'flags' of a reply: the request's BROADCAST bit, set in a DHCPNAK
/// through a relay (RFC 2131 section 4.3.2); the reserved bits zero.
fn flags(request: &Request, answer: Answer) -> u16 {
    let relayed_nak = matches!(answer, Answer::Nak) & (request.header.giaddr != 0);
    if relayed_nak | request.broadcast() {
        0x8000
    } else {
        0
    }
}

/// 'ciaddr' of a reply: the request's in a DHCPACK to a DHCPREQUEST, else 0
/// (RFC 2131 Table 3).
const fn ciaddr(request: &Request, answer: Answer) -> u32 {
    match answer {
        Answer::Ack => request.header.ciaddr,
        _ => 0,
    }
}

/// 'siaddr' of a reply: the boot server, 0 in a DHCPNAK.
const fn siaddr(config: Config<'_>, answer: Answer) -> u32 {
    match answer {
        Answer::Nak => 0,
        _ => config.rules.boot_server,
    }
}

/// The fixed fields of a reply to `request` (RFC 2131 Table 3).
pub(super) fn fixed(
    config: Config<'_>,
    request: &Request,
    answer: Answer,
    yiaddr: u32,
) -> dhcp::Fixed {
    dhcp::Fixed {
        header: dhcp::Header {
            op: 2,
            htype: request.header.htype,
            hlen: request.header.hlen,
            hops: 0,
            xid: request.header.xid,
            secs: 0,
            flags: flags(request, answer),
            ciaddr: ciaddr(request, answer),
            yiaddr,
            siaddr: siaddr(config, answer),
            giaddr: request.header.giaddr,
        },
        chaddr: request.chaddr,
        overload: dhcp::Overload::None,
    }
}

/// Encodes the reply into the front of `out`, its options in the order
/// the client requested them; its length, `None` when it does not encode.
/// 'sname' and 'file' carry the configured names, empty in a DHCPNAK.
pub(super) fn encode(
    config: Config<'_>,
    request: &Request,
    joined: &[u8],
    answer: Answer,
    fixed: &dhcp::Fixed,
    draft: &mut Draft,
    out: &mut [u8],
) -> Option<usize> {
    let count = draft.count;
    dhcp::order_reply_options(request.prl.value(joined), &mut draft.entries[..count]);
    let used = draft.used;
    let entries = &draft.entries[..count];
    let values = &draft.values[..used];
    let window = &mut out[..REPLY_BYTES_MAX];
    let encoded = if matches!(answer, Answer::Nak) {
        let empty: [u8; 0] = [];
        dhcp::encode_message(fixed, &empty, &empty, entries, values, window)
    } else {
        dhcp::encode_message(
            fixed,
            octets(config.values, config.rules.server_name),
            octets(config.values, config.rules.boot_file),
            entries,
            values,
            window,
        )
    };
    match encoded {
        Ok(n) => Some(n),
        Err(_) => None,
    }
}

/// To `address` on the client port, resolved by the lower layer.
const fn to_client(own: u32, address: u32) -> Dest {
    Dest {
        source: Ipv4Addr::from_bits(own),
        destination: Ipv4Addr::from_bits(address),
        port: 68,
        link: Link::Resolve,
    }
}

/// To the limited broadcast address on the client port.
const fn broadcast(own: u32) -> Dest {
    Dest {
        source: Ipv4Addr::from_bits(own),
        destination: Ipv4Addr::BROADCAST,
        port: 68,
        link: Link::Broadcast,
    }
}

/// To `yiaddr` at the client's hardware address.
fn to_hardware(own: u32, request: &Request, yiaddr: u32) -> Dest {
    let hlen = request.header.hlen;
    let mut address = [0; 16];
    address[..hlen as usize].copy_from_slice(&request.chaddr[..hlen as usize]);
    Dest {
        source: Ipv4Addr::from_bits(own),
        destination: Ipv4Addr::from_bits(yiaddr),
        port: 68,
        link: Link::Hardware {
            length: hlen,
            address,
        },
    }
}

/// `ReplyDestOk` (RFC 2131 sections 3.4, 4.1, 4.3.2 and 4.3.5): a DHCPACK to
/// a DHCPINFORM to its 'ciaddr'; a relayed reply to the relay's server
/// port; a local DHCPNAK broadcast; a client with an address to it; a
/// client that set the BROADCAST bit broadcast; otherwise to the offered
/// address at the client's hardware address, or broadcast when the lower
/// layer cannot send there without ARP or 'chaddr' holds no six-octet
/// hardware address ('hlen' other than 6, which an Ethernet address is):
/// "If unicasting is not possible, the message MAY be sent as an IP
/// broadcast".
pub(super) fn destination(
    config: Config<'_>,
    request: &Request,
    answer: Answer,
    yiaddr: u32,
    own: u32,
) -> Dest {
    if matches!(answer, Answer::Inform) {
        return to_client(own, request.header.ciaddr);
    }
    if request.header.giaddr != 0 {
        return Dest {
            source: Ipv4Addr::from_bits(own),
            destination: Ipv4Addr::from_bits(request.header.giaddr),
            port: 67,
            link: Link::Resolve,
        };
    }
    if matches!(answer, Answer::Nak) {
        return broadcast(own);
    }
    if request.header.ciaddr != 0 {
        return to_client(own, request.header.ciaddr);
    }
    if request.broadcast() {
        return broadcast(own);
    }
    if request.header.hlen != 6 {
        return broadcast(own);
    }
    if config.rules.unicasts_unconfigured {
        to_hardware(own, request, yiaddr)
    } else {
        broadcast(own)
    }
}
