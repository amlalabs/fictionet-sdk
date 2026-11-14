//! Ethernet frames: reading and writing them, and the link-local answers
//! the link gives itself (ARP and IPv6 neighbor advertisements).
//!
//! Everything here is pure: it takes bytes and returns bytes. The VM is
//! run by the agent, so every frame is read as hostile input: no length
//! is trusted before it is checked.

use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};

use fictionet::stdlib::network::ip::{self, Fields, Header};
use fictionet::stdlib::network::route::Prefix;
use fictionet::stdlib::network::udp;
use fictionet::stdlib::protocols::arp;
use fictionet::stdlib::protocols::ndp::{self, NdOption, NeighborAdvertisement};

/// A MAC address.
pub type Mac = [u8; 6];

/// The broadcast MAC.
pub const BROADCAST: Mac = [0xff; 6];

/// The EtherType of IPv4.
pub const IPV4: u16 = 0x0800;
/// The EtherType of ARP.
pub const ARP: u16 = 0x0806;
/// The EtherType of IPv6.
pub const IPV6: u16 = 0x86dd;

/// The length of an Ethernet header.
pub const HEADER: usize = 14;

const UDP: u8 = 17;
pub(super) const ICMPV6: u8 = 58;

/// An Ethernet frame, read.
pub struct Frame<'a> {
    /// The destination MAC.
    pub dst: Mac,
    /// The source MAC.
    pub src: Mac,
    /// The type of the payload, such as [`IPV4`].
    pub ethertype: u16,
    /// Everything after the header, padding included.
    pub payload: &'a [u8],
}

impl<'a> Frame<'a> {
    /// Reads a frame. `None` if it is shorter than a header.
    pub fn parse(b: &'a [u8]) -> Option<Frame<'a>> {
        if b.len() < HEADER {
            return None;
        }
        Some(Frame {
            dst: b[0..6].try_into().unwrap(),
            src: b[6..12].try_into().unwrap(),
            ethertype: u16::from_be_bytes([b[12], b[13]]),
            payload: &b[HEADER..],
        })
    }
}

/// Whether a MAC is a group (broadcast or multicast) address.
pub fn is_group(mac: &Mac) -> bool {
    mac[0] & 1 == 1
}

/// An Ethernet header.
pub fn header(dst: Mac, src: Mac, ethertype: u16) -> [u8; HEADER] {
    let mut h = [0u8; HEADER];
    h[0..6].copy_from_slice(&dst);
    h[6..12].copy_from_slice(&src);
    h[12..14].copy_from_slice(&ethertype.to_be_bytes());
    h
}

/// A whole frame: a header, then `payload`, padded to Ethernet's minimum
/// of 60 bytes.
pub fn frame(dst: Mac, src: Mac, ethertype: u16, payload: &[u8]) -> Vec<u8> {
    let mut f = Vec::with_capacity((HEADER + payload.len()).max(60));
    f.extend_from_slice(&header(dst, src, ethertype));
    f.extend_from_slice(payload);
    if f.len() < 60 {
        f.resize(60, 0);
    }
    f
}

/// The Ethernet destination and type for an IP packet on its way to the
/// VM: broadcast for 255.255.255.255, the multicast MAC for a multicast
/// address, and otherwise `vm`. Unicast is dropped until the VM's MAC is
/// known. `None` if the packet is neither IPv4 nor IPv6.
///
/// A known subnet's directed broadcast also uses the broadcast MAC.
/// Prefixes /31 and /32 have no directed broadcast. With Family::FromWorld,
/// the link does not know the subnet and treats directed broadcasts as unicast.
pub(super) fn destination(
    packet: &[u8],
    vm: Option<Mac>,
    subnet: Option<(Ipv4Addr, u8)>,
) -> Option<(Mac, u16)> {
    match packet.first()? >> 4 {
        4 if packet.len() >= 20 => {
            let d: [u8; 4] = packet[16..20].try_into().unwrap();
            let mac = if d == [255; 4]
                || subnet.is_some_and(|(addr, prefix)| {
                    Prefix {
                        addr: addr.into(),
                        len: prefix,
                    }
                    .broadcast()
                        == Some(Ipv4Addr::from(d))
                }) {
                BROADCAST
            } else if Ipv4Addr::from(d).is_multicast() {
                [0x01, 0x00, 0x5e, d[1] & 0x7f, d[2], d[3]]
            } else {
                vm?
            };
            Some((mac, IPV4))
        }
        6 if packet.len() >= 40 => {
            let d = destination_v6(packet);
            let mac = if d.is_multicast() {
                multicast_mac(d)
            } else {
                vm?
            };
            Some((mac, IPV6))
        }
        _ => None,
    }
}

/// The IP packet in an IPv4 or IPv6 frame's payload, without the padding
/// Ethernet may add after it. `None` if the header is broken or says the
/// packet is longer than the payload.
pub fn ip_packet(ethertype: u16, payload: &[u8]) -> Option<&[u8]> {
    let version = match ethertype {
        IPV4 => 4,
        IPV6 => 6,
        _ => return None,
    };
    if payload.first()? >> 4 != version {
        return None;
    }
    let h = Header::parse(payload)?;
    Some(&payload[..h.payload.end])
}

// Packet building, on the stdlib's IP layer

/// An IPv4 packet around `payload`, with TTL 64, identification 0, no
/// flags and a correct header checksum.
pub(super) fn ipv4(src: Ipv4Addr, dst: Ipv4Addr, proto: u8, payload: &[u8]) -> Vec<u8> {
    ip::packet_with(
        src.into(),
        dst.into(),
        proto,
        Fields {
            dont_fragment: false,
            ..Fields::default()
        },
        payload,
    )
    .into_vec()
}

/// A UDP datagram in an IPv4 packet, with a correct checksum.
pub(super) fn udp4(src: Ipv4Addr, sport: u16, dst: Ipv4Addr, dport: u16, data: &[u8]) -> Vec<u8> {
    ipv4(
        src,
        dst,
        UDP,
        &udp(src.into(), sport, dst.into(), dport, data),
    )
}

/// A UDP datagram from `src` to `dst`, with a correct checksum.
fn udp(src: IpAddr, sport: u16, dst: IpAddr, dport: u16, data: &[u8]) -> Vec<u8> {
    let len = udp::encoded_len(src, dst, data.len()).expect("a DHCP reply fits one IP packet");
    let mut u = vec![0; len];
    udp::encode(
        SocketAddr::new(src, sport),
        SocketAddr::new(dst, dport),
        data,
        &mut u,
    )
    .expect("a checked UDP length fits");
    u
}

/// An IPv6 packet around `payload`.
pub(super) fn ipv6(
    src: Ipv6Addr,
    dst: Ipv6Addr,
    next: u8,
    hop_limit: u8,
    payload: &[u8],
) -> Vec<u8> {
    ip::packet_with(
        src.into(),
        dst.into(),
        next,
        Fields {
            ttl: hop_limit,
            ..Fields::default()
        },
        payload,
    )
    .into_vec()
}

/// A UDP datagram in an IPv6 packet, with a correct checksum.
pub(super) fn udp6(src: Ipv6Addr, sport: u16, dst: Ipv6Addr, dport: u16, data: &[u8]) -> Vec<u8> {
    ipv6(
        src,
        dst,
        UDP,
        64,
        &udp(src.into(), sport, dst.into(), dport, data),
    )
}


/// The link-local address an interface with MAC `mac` gives itself:
/// fe80::/64 with the modified EUI-64 interface identifier, which puts
/// ff:fe in the middle of the MAC and flips its universal/local bit
/// ([RFC 4291](https://www.rfc-editor.org/rfc/rfc4291) appendix A;
/// [RFC 2464](https://www.rfc-editor.org/rfc/rfc2464) sections 4 and 5).
pub fn link_local(mac: Mac) -> Ipv6Addr {
    let mut a = [0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xfe, 0, 0, 0];
    a[8..11].copy_from_slice(&mac[..3]);
    a[8] ^= 0x02;
    a[13..].copy_from_slice(&mac[3..]);
    Ipv6Addr::from(a)
}

/// The Ethernet MAC an IPv6 multicast group is sent to: 33:33 followed by
/// the group's last 32 bits
/// ([RFC 2464](https://www.rfc-editor.org/rfc/rfc2464) section 7). An
/// interface that joins a group accepts frames to this MAC.
pub fn multicast_mac(group: Ipv6Addr) -> Mac {
    let g = group.octets();
    [0x33, 0x33, g[12], g[13], g[14], g[15]]
}

// ARP and neighbor discovery

/// The answer to an ARP request from the VM: a reply frame that gives
/// `gateway`, the link's own MAC, for the asked address. The link answers for every
/// address, as a proxy ARP router does, so every packet the VM sends
/// reaches the link, and the world decides what is there. It does not
/// answer:
///
/// - probes (sender address 0.0.0.0) and gratuitous ARP (sender address
///   equal to the target): an answer would tell the VM its own address is
///   taken;
/// - questions about `own`, the address the link handed the VM, for the same
///   reason;
/// - anything that is not an Ethernet/IPv4 request.
pub(super) fn arp_reply(
    payload: &[u8],
    vm: Mac,
    gateway: Mac,
    own: Option<Ipv4Addr>,
) -> Option<Vec<u8>> {
    let request = arp::Packet::receive(payload).ok()?;
    if request.operation != arp::Operation::Request
        || request.sender_ip.is_unspecified()
        || request.sender_ip == request.target_ip
        || Some(request.target_ip) == own
    {
        return None;
    }
    let reply = request.reply(gateway);
    Some(frame(vm, gateway, ARP, &reply.encode()))
}

/// What the link needs to know about the transport of one IP packet from
/// the VM. [`Header::check`] reads the extension headers and fragments,
/// with the parser the world's own stack uses; this adds the UDP port and
/// the ICMPv6 type.
#[derive(Debug, PartialEq, Eq)]
pub(super) enum Upper<'a> {
    /// A whole UDP datagram: its destination port and payload.
    Udp { port: u16, payload: &'a [u8] },
    /// The first fragment of a UDP datagram: its destination port. The rest
    /// of the datagram is in later fragments, which the link does not keep.
    UdpFragment { port: u16 },
    /// An ICMPv6 message: its type, and the message from its first byte.
    /// With `fragment`, this is the first fragment of a longer message.
    Icmp6 {
        kind: u8,
        msg: &'a [u8],
        fragment: bool,
    },
    /// Any other transport, or a fragment other than the first, which
    /// holds no transport header.
    Other,
    /// The world must process an IPv6 Parameter Problem.
    Problem,
}

/// A packet whose transport the link cannot read: an IPv6 extension header
/// that runs past its end, a UDP or ICMPv6 header cut short, or a UDP length
/// that does not fit the packet. IPv6 Parameter Problems are passed separately.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct Unreadable;

/// Reads the transport of an IP packet, which [`ip_packet`] has checked.
/// Checks complete UDP lengths, but leaves checksums to the recipient.
pub(super) fn upper(packet: &[u8]) -> Result<Upper<'_>, Unreadable> {
    let h = match Header::check(packet) {
        Ok(h) => h,
        Err(ip::Reject::Problem { .. }) => return Ok(Upper::Problem),
        Err(ip::Reject::Discard) => return Err(Unreadable),
    };
    // An atomic fragment is a whole packet, but neighbor discovery may not
    // carry a fragment header at all (RFC 6980), so it counts as a fragment
    // here. A fragment after the first holds no transport header.
    let fragment = match h.fragment {
        Some(f) if f.offset != 0 => return Ok(Upper::Other),
        f => f.is_some(),
    };
    let (proto, bytes) = (h.protocol, h.payload(packet));
    match proto {
        UDP => {
            if fragment {
                if bytes.len() < 8 {
                    return Err(Unreadable);
                }
                let port = u16::from_be_bytes([bytes[2], bytes[3]]);
                return Ok(Upper::UdpFragment { port });
            }
            let datagram = udp::Datagram::parse(bytes).ok_or(Unreadable)?;
            Ok(Upper::Udp {
                port: datagram.destination_port(),
                payload: datagram.payload(),
            })
        }
        ICMPV6 if packet[0] >> 4 == 6 => {
            if bytes.len() < 4 {
                return Err(Unreadable);
            }
            Ok(Upper::Icmp6 {
                kind: bytes[0],
                msg: bytes,
                fragment,
            })
        }
        _ => Ok(Upper::Other),
    }
}

/// The ICMPv6 types of neighbor discovery and redirects, which only make
/// sense on one link.
pub(super) fn is_neighbor_discovery(kind: u8) -> bool {
    (ndp::kind::ROUTER_SOLICITATION..=ndp::kind::REDIRECT).contains(&kind)
}

/// Reads a neighbor discovery message `msg` from the VM in `packet`, an
/// IPv6 packet [`ip_packet`] has checked, and checks it as RFC 4861 asks
/// of a receiver. `None` if it is not valid. The checksum is not checked:
/// it belongs to the recipient, because a VM backend may leave it to an
/// offload.
pub(super) fn neighbor_discovery(packet: &[u8], msg: &[u8]) -> Option<ndp::Message> {
    let envelope = ndp::Envelope::of(packet)?;
    let message = ndp::Message::parse(msg).ok()?;
    message.validate(&envelope).ok()?;
    Some(message)
}

/// Whether a packet that calls for Parameter Problem hides neighbor discovery.
pub(super) fn problem_hides_neighbor_discovery(packet: &[u8]) -> bool {
    Header::parse(packet).is_some_and(|h| {
        h.protocol == ICMPV6
            && h.payload(packet)
                .first()
                .is_some_and(|kind| is_neighbor_discovery(*kind))
    })
}

/// The answer to a neighbor solicitation from the VM: a neighbor
/// advertisement that gives `gateway`, the link's own MAC, for the target, for the same
/// reason [`arp_reply`] answers every address. It does not answer
/// duplicate address detection (source `::`), a target that is the source,
/// `own` or multicast, or a solicitation with invalid fields or options.
pub(super) fn neighbor_advert(
    packet: &[u8],
    msg: &[u8],
    vm: Mac,
    gateway: Mac,
    own: Option<Ipv6Addr>,
) -> Option<Vec<u8>> {
    let Some(ndp::Message::NeighborSolicitation(ns)) = neighbor_discovery(packet, msg) else {
        return None;
    };
    let (src, target) = (source_v6(packet), ns.target);
    if src.is_unspecified() || src == target || Some(target) == own {
        return None;
    }
    // Router, solicited and override: the VM may use the link as a router
    // for any address, so the router flag is always set.
    let na = ndp::Message::NeighborAdvertisement(NeighborAdvertisement {
        router: true,
        solicited: true,
        overrides: true,
        target,
        options: vec![NdOption::TargetLinkLayer(gateway)],
    });
    // A source no answer can go to, such as a multicast one, gets none.
    let ip = na.packet(target, src).ok()?;
    Some(frame(vm, gateway, IPV6, &ip))
}


/// The source address of an IPv4 packet. The packet must be at
/// least a header long, as [`ip_packet`] checks.
pub(super) fn source_v4(packet: &[u8]) -> Ipv4Addr {
    Ipv4Addr::new(packet[12], packet[13], packet[14], packet[15])
}

/// The source address of an IPv6 packet. The packet must be at least a
/// header long, as [`ip_packet`] checks.
pub(super) fn source_v6(packet: &[u8]) -> Ipv6Addr {
    address_v6(&packet[8..24])
}

/// The destination address of an IPv6 packet, which must be at least a
/// header long.
pub(super) fn destination_v6(packet: &[u8]) -> Ipv6Addr {
    address_v6(&packet[24..40])
}

/// An IPv6 address from a sixteen-byte field.
fn address_v6(bytes: &[u8]) -> Ipv6Addr {
    Ipv6Addr::from(<[u8; 16]>::try_from(bytes).unwrap())
}

