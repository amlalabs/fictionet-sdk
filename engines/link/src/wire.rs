//! Octets on the wire: a device's frames to and from the record the link
//! takes and gives, and the ARP and Neighbor Discovery messages the link
//! reads and writes, through the workspace's codecs.

use fictionet_codec::parse::{Borrowed, Fed, Span};
use fictionet_codec::{Emit, Parse};
use fictionet_core::pool::Packet;
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_interface_frames::{Frame, Payload, Tci};
use fictionet_proto_link::{arp, ethernet, ndp};

use crate::setup::Mac;

/// The broadcast Ethernet address.
pub const BROADCAST: Mac = [0xff; 6];

/// `EtherType` of IPv4 (RFC 894).
pub const IPV4: u16 = 0x0800;
/// `EtherType` of ARP (RFC 826), the ARP codec's.
pub const ARP: u16 = arp::ETHER_TYPE;
/// `EtherType` of IPv6 (RFC 2464 section 3).
pub const IPV6: u16 = 0x86dd;

/// A received frame's octets, without FCS, as the frame record: the packet
/// is narrowed to the client data in place. `None` when the octets are no
/// Ethernet frame (IEEE 802.3 clause 3; IEEE 802.1Q clause 9).
pub fn decode<P: Packet>(packet: P) -> Option<Frame<P>> {
    let Ok(frame) = ethernet::decode(packet.as_ref()) else {
        return None;
    };
    let tag = match frame.tag {
        Some(control) => Some(Tci {
            pcp: (control >> 13) as u8,
            dei: control & 0x1000 != 0,
            vid: control & 0x0fff,
        }),
        None => None,
    };
    let payload = match frame.payload {
        ethernet::Payload::Typed(ether_type, span) => match packet.part(span.start, span.end) {
            Some(data) => Payload::Typed { ether_type, data },
            None => return None,
        },
        ethernet::Payload::Llc(span) => match packet.part(span.start, span.end) {
            Some(data) => Payload::Llc { data },
            None => return None,
        },
    };
    Some(Frame {
        dst: frame.destination,
        src: frame.source,
        tag,
        payload,
    })
}

/// Writes a frame for the wire into `out`, giving how many octets it wrote.
///
/// The octets are its header, its client data and the zero pad to 60
/// octets (IEEE 802.3 clause 3.2.8). `None` when the frame cannot be sent
/// or `out` is too short.
pub fn encode<P: AsRef<[u8]>>(frame: &Frame<P>, out: &mut [u8]) -> Option<usize> {
    let tag = match frame.tag {
        Some(tci) => Some(u16::from(tci.pcp) << 13 | u16::from(tci.dei) << 12 | tci.vid),
        None => None,
    };
    let (body, data) = match &frame.payload {
        Payload::Typed { ether_type, data } => (ethernet::Client::Typed(*ether_type), data),
        Payload::Llc { data } => (ethernet::Client::Llc, data),
    };
    let request = ethernet::Request {
        destination: frame.dst,
        source: frame.src,
        tag,
        body,
        data: data.as_ref(),
    };
    let Some(mut emitter) = ethernet::encode(&request) else {
        return None;
    };
    let (used, done) = emitter.emit(out);
    if done { Some(used) } else { None }
}

/// An RFC 826 packet for Ethernet and IPv4: hardware addresses of six
/// octets and protocol addresses of four.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArpPacket {
    pub(crate) hardware: u16,
    pub(crate) protocol: u16,
    pub(crate) operation: u16,
    pub(crate) sender_mac: Mac,
    pub(crate) sender: u32,
    pub(crate) target_mac: Mac,
    pub(crate) target: u32,
}

fn mac_at(bytes: &[u8], span: &Span) -> Mac {
    let mut mac = [0; 6];
    mac.copy_from_slice(&bytes[span.start..span.end]);
    mac
}

const fn ipv4_at(bytes: &[u8], span: &Span) -> u32 {
    let s = span.start;
    u32::from_be_bytes([bytes[s], bytes[s + 1], bytes[s + 2], bytes[s + 3]])
}

/// An ARP packet's fields, when its address lengths are Ethernet's and
/// IPv4's (RFC 826: "ar$hln ... ar$pln").
pub fn read_arp(bytes: &[u8]) -> Option<ArpPacket> {
    let Ok(decoded) = arp::decode(bytes) else {
        return None;
    };
    if decoded.header.hardware_len != 6 || decoded.header.protocol_len != 4 {
        return None;
    }
    Some(ArpPacket {
        hardware: decoded.header.hardware.get(),
        protocol: decoded.header.protocol.get(),
        operation: decoded.header.operation.get(),
        sender_mac: mac_at(bytes, &decoded.sender_hardware),
        sender: ipv4_at(bytes, &decoded.sender_protocol),
        target_mac: mac_at(bytes, &decoded.target_hardware),
        target: ipv4_at(bytes, &decoded.target_protocol),
    })
}

/// The 28 octets of an ARP packet, written into `out`.
pub fn write_arp(packet: &ArpPacket, out: &mut [u8]) -> bool {
    let sender = packet.sender.to_be_bytes();
    let target = packet.target.to_be_bytes();
    let request = arp::Request {
        hardware: packet.hardware,
        protocol: packet.protocol,
        operation: packet.operation,
        sender_hardware: &packet.sender_mac,
        sender_protocol: &sender,
        target_hardware: &packet.target_mac,
        target_protocol: &target,
    };
    let Some(mut emitter) = arp::encode(&request) else {
        return false;
    };
    let (used, done) = emitter.emit(out);
    done && used == 28
}

/// The IPv6 fields a Neighbor Discovery message is checked with.
#[derive(Clone, Copy, Debug)]
pub struct Envelope {
    pub(crate) source: u128,
    pub(crate) destination: u128,
    pub(crate) hop_limit: u8,
    /// Where the `ICMPv6` message starts.
    pub(crate) start: usize,
    /// Where it ends.
    pub(crate) end: usize,
}

fn u128_at(bytes: &[u8], at: usize) -> u128 {
    let mut octets = [0; 16];
    octets.copy_from_slice(&bytes[at..at + 16]);
    u128::from_be_bytes(octets)
}

/// The IPv6 source of a packet, or zero when it is too short.
pub fn source6(bytes: &[u8]) -> u128 {
    if bytes.len() < 40 {
        0
    } else {
        u128_at(bytes, 8)
    }
}

/// The IPv6 destination of a packet, or zero when it is too short.
pub fn destination6(bytes: &[u8]) -> u128 {
    if bytes.len() < 40 {
        0
    } else {
        u128_at(bytes, 24)
    }
}

/// The `ICMPv6` message of an IPv6 packet whose type is one of Neighbor
/// Discovery's (RFC 4861 4), behind hop-by-hop, destination options and
/// routing headers (RFC 8200 4). `None` for any other packet: those go to
/// IP.
pub fn nd_envelope(bytes: &[u8]) -> Option<Envelope> {
    if bytes.len() < 40 || bytes[0] >> 4 != 6 {
        return None;
    }
    let size = usize::from(u16::from_be_bytes([bytes[4], bytes[5]]));
    if bytes.len() - 40 < size {
        return None;
    }
    let end = 40 + size;
    let mut next = bytes[6];
    let mut at = 40;
    let mut valid = true;
    while valid & (next != 58) {
        let known = (next == 0) | (next == 60) | (next == 43);
        if !known | ((next == 0) & (at != 40)) | (end - at < 8) {
            valid = false;
        } else {
            let length = 8 * (usize::from(bytes[at + 1]) + 1);
            if (end - at < length) | ((next == 43) & (bytes[at + 3] != 0)) {
                valid = false;
            } else {
                next = bytes[at];
                at += length;
            }
        }
    }
    if !valid || at >= end {
        return None;
    }
    if bytes[at] < ndp::kind::ROUTER_SOLICITATION || bytes[at] > ndp::kind::REDIRECT {
        return None;
    }
    Some(Envelope {
        source: u128_at(bytes, 8),
        destination: u128_at(bytes, 24),
        hop_limit: bytes[7],
        start: at,
        end,
    })
}

/// A Neighbor Discovery message the codec has checked (RFC 4861 6.1 and
/// 7.1): its fixed fields and where its options lie in the packet.
#[derive(Clone, Copy, Debug)]
pub struct Message {
    pub(crate) header: ndp::Header,
    pub(crate) options: Span,
}

fn parse_step<R: ndp::ReceiverView>(
    parser: &mut ndp::Message<R>,
    input: &mut Piece<Borrowed<'_>>,
    header: &mut Option<(ndp::Header, usize)>,
) -> bool {
    parser.step(Time(0), input);
    match parser.next() {
        Some(Ok(Fed::More(ndp::Event::Header(found)))) => {
            *header = Some((found, input.start()));
            true
        }
        Some(Err(_)) => false,
        _ => true,
    }
}

/// Checks the message `envelope` locates in `bytes`, as the interface
/// `view` receives it.
pub fn read_nd<R: ndp::ReceiverView>(
    bytes: &[u8],
    envelope: &Envelope,
    view: R,
) -> Option<Message> {
    let codec_envelope = ndp::Envelope {
        source: envelope.source,
        destination: envelope.destination,
        hop_limit: envelope.hop_limit,
        extension_length: envelope.start - 40,
        security_overhead: 0,
        checksum_destination: None,
    };
    let Ok(mut parser) = ndp::Message::receiving(codec_envelope, view) else {
        return None;
    };
    let mut input = Piece::new(Borrowed(&bytes[envelope.start..envelope.end]));
    let mut header = None;
    let mut valid = true;
    while valid & !input.is_empty() {
        valid = parse_step(&mut parser, &mut input, &mut header);
    }
    if !valid {
        return None;
    }
    let Ok(()) = parser.end() else {
        return None;
    };
    match (parser.next(), header) {
        (Some(Ok(Fed::Last(ndp::Event::End))), Some((found, after))) => Some(Message {
            header: found,
            options: Span {
                start: envelope.start + after,
                end: envelope.end,
            },
        }),
        _ => None,
    }
}

/// A recognized option of a received message (RFC 4861 4.6).
#[derive(Clone, Copy, Debug)]
pub enum NdOption {
    Source(Mac),
    Target(Mac),
    Prefix(PrefixOption),
    Mtu(u32),
}

/// A Prefix Information option (RFC 4861 4.6.2), its prefix's bits after
/// the length cleared.
#[derive(Clone, Copy, Debug)]
pub struct PrefixOption {
    pub(crate) length: u8,
    pub(crate) on_link: bool,
    pub(crate) autonomous: bool,
    /// Seconds; all ones is infinity.
    pub(crate) valid: u32,
    pub(crate) preferred: u32,
    pub(crate) prefix: u128,
}

const fn word_at(bytes: &[u8], at: usize) -> u32 {
    u32::from_be_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]])
}

/// Whether a message of this kind uses an option of type `kind`: source
/// link address in RS and NS, target link address in NA and Redirect, and
/// source link address, Prefix Information and MTU in RA (RFC 4861 4.1 to
/// 4.5).
const fn option_used(header: &ndp::Header, kind: u8) -> bool {
    match header {
        ndp::Header::RouterSolicitation | ndp::Header::NeighborSolicitation { .. } => kind == 1,
        ndp::Header::RouterAdvertisement { .. } => kind == 1 || kind == 3 || kind == 5,
        ndp::Header::NeighborAdvertisement { .. } | ndp::Header::Redirect { .. } => kind == 2,
    }
}

fn read_option(bytes: &[u8]) -> Option<NdOption> {
    match bytes[0] {
        1 | 2 => {
            if bytes.len() != 8 {
                return None;
            }
            let mut mac = [0; 6];
            mac.copy_from_slice(&bytes[2..8]);
            if bytes[0] == 1 {
                Some(NdOption::Source(mac))
            } else {
                Some(NdOption::Target(mac))
            }
        }
        5 => {
            if bytes.len() == 8 {
                Some(NdOption::Mtu(word_at(bytes, 4)))
            } else {
                None
            }
        }
        3 => {
            if bytes.len() != 32 {
                return None;
            }
            let length = bytes[2];
            let mut prefix = u128_at(bytes, 16);
            if length == 0 {
                prefix = 0;
            } else if length < 128 {
                prefix &= u128::MAX << (128 - u32::from(length));
            }
            Some(NdOption::Prefix(PrefixOption {
                length,
                on_link: bytes[3] & 0x80 != 0,
                autonomous: bytes[3] & 0x40 != 0,
                valid: word_at(bytes, 4),
                preferred: word_at(bytes, 8),
                prefix,
            }))
        }
        _ => None,
    }
}

/// The next option of `message` a host uses, from `cursor` on, in the
/// order received (RFC 4861 9: "options ... processed independently of
/// their order"). Options of other kinds are passed over (RFC 4861 4.6:
/// "Receivers MUST silently ignore any options they do not recognize").
pub fn next_option(bytes: &[u8], message: &Message, cursor: &mut usize) -> Option<NdOption> {
    if *cursor < message.options.start {
        *cursor = message.options.start;
    }
    while *cursor + 2 <= message.options.end {
        let at = *cursor;
        let size = usize::from(bytes[at + 1]) * 8;
        if size == 0 || size > message.options.end - at {
            return None;
        }
        *cursor += size;
        if option_used(&message.header, bytes[at])
            && let Some(option) = read_option(&bytes[at..at + size])
        {
            return Some(option);
        }
    }
    None
}

/// Writes an IPv6 packet holding a Neighbor Discovery message from the
/// interface into `out`: the fixed IPv6 header with Hop Limit 255 (RFC 4861
/// 4), the message, and a link-layer address option when `link` names one
/// (type 1 or 2, RFC 4861 4.6.1; RFC 2464 section 6). Gives its length.
pub fn write_nd(
    source: u128,
    destination: u128,
    header: ndp::Header,
    link: Option<(u8, Mac)>,
    out: &mut [u8],
) -> Option<usize> {
    let mut option = [0; 8];
    let option_len = match link {
        Some((kind, mac)) => {
            option[0] = kind;
            option[1] = 1;
            let mut at = 0;
            while at < 6 {
                option[2 + at] = mac[at];
                at += 1;
            }
            8
        }
        None => 0,
    };
    let envelope = ndp::Envelope {
        source,
        destination,
        hop_limit: ndp::HOP_LIMIT,
        extension_length: 0,
        security_overhead: 0,
        checksum_destination: None,
    };
    let Ok(mut emitter) = ndp::PutMessage::new(envelope, header, &option[..option_len]) else {
        return None;
    };
    if out.len() < 40 {
        return None;
    }
    let (used, done) = emitter.emit(&mut out[40..]);
    if !done {
        return None;
    }
    let length = (used as u16).to_be_bytes();
    let head = [0x60, 0, 0, 0, length[0], length[1], 58, ndp::HOP_LIMIT];
    out[..8].copy_from_slice(&head);
    out[8..24].copy_from_slice(&source.to_be_bytes());
    out[24..40].copy_from_slice(&destination.to_be_bytes());
    Some(40 + used)
}

/// The length of the message `write_nd` makes with this header and an
/// option or none (RFC 4861 4.1, 4.3, 4.4).
pub const fn nd_length(header: &ndp::Header, link: bool) -> usize {
    let fixed = match header {
        ndp::Header::RouterSolicitation => 8,
        ndp::Header::RouterAdvertisement { .. } => 16,
        ndp::Header::NeighborSolicitation { .. } | ndp::Header::NeighborAdvertisement { .. } => 24,
        ndp::Header::Redirect { .. } => 40,
    };
    40 + fixed + if link { 8 } else { 0 }
}
