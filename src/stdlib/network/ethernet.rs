//! Ethernet lowering: a virtual machine's network card, carried as IP
//! packets.
//!
//! A VM sends and takes Ethernet frames. A world speaks IP packets. A
//! [`Link`] stands between them on the VM's side: it reads each frame from
//! the VM, answers the link-local questions itself (ARP and IPv6 neighbor
//! discovery, and DHCP when it was given addresses to hand out), passes the
//! IP packets on, and puts an Ethernet header on each packet for the VM.
//! It does no I/O: whatever carries the frames, such as
//! `fictionet attach tap` or an embedded VM, reads and writes them
//! and calls the link. [`stream`] splits the length-prefixed frame stream
//! that QEMU, libkrun and passt use.
//!
//! Every frame comes from the VM, which the agent runs, so every frame is
//! read as hostile input.
//!
//! A [`Host`] is the other side: one host on a segment, for a world that
//! owns a network card. It answers ARP and neighbor solicitations for its
//! own addresses, checks its IPv6 addresses for duplicates, joins its
//! multicast groups, and finds its gateways. [`host`] describes it.

pub mod frame;
pub mod host;
pub mod stream;

mod addresses;

use std::net::{Ipv4Addr, Ipv6Addr};

use fictionet::stdlib::protocols::{dhcp, dhcpv6, ndp};

pub use addresses::{Cidr, Family, Lease, RA_EVERY};
use frame::{Frame, Mac, Upper};
pub use host::Host;

/// The VM's side of the link: what to do with each frame from the VM, and
/// how to frame each packet from the world. It does no I/O.
pub struct Link {
    /// The link's own MAC: the gateway's, as the VM sees it.
    gateway: Mac,
    v4: Family<Ipv4Addr>,
    v6: Family<Ipv6Addr>,
    mtu: u16,
    /// The VM's MAC, learned from its first frame.
    vm: Option<Mac>,
}

/// What to do with one frame from the VM.
#[derive(Debug, PartialEq, Eq)]
pub enum FromVm<'a> {
    /// Send this IP packet to the world.
    World(&'a [u8]),
    /// Send this frame back to the VM: an answer the link gives itself.
    Answer(Vec<u8>),
    /// Drop the frame.
    Drop(Why),
}

/// Why a frame from the VM was dropped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Why {
    /// Short headers, inconsistent lengths, an IP header the stack silently
    /// discards, or an unreadable UDP or ICMPv6 transport.
    Malformed,
    /// Longer than the MTU allows.
    TooBig,
    /// From a MAC other than the VM's first one.
    OtherSource,
    /// To a unicast MAC other than the link's own.
    NotForUs,
    /// Neither ARP, IPv4 nor IPv6 (VLAN tags and LLDP, for example).
    OtherType,
    /// A link-local message the link handled, or chose not to answer.
    Handled,
    /// An IP packet from a source other than the address the link handed
    /// out.
    Spoofed,
}

impl<A: Copy> Family<A> {
    fn address(&self) -> Option<A> {
        match self {
            Family::Serve(lease) => Some(lease.addr.addr),
            _ => None,
        }
    }

    /// What to do with a DHCP request or router solicitation: answered
    /// by `answer` when the link serves this family, passed to the world
    /// when the world sets it up, and dropped when it is off.
    fn handle<'a>(
        &self,
        packet: &'a [u8],
        answer: impl FnOnce(&Lease<A>) -> Option<Vec<u8>>,
    ) -> FromVm<'a> {
        match self {
            Family::Serve(lease) => {
                answer(lease).map_or(FromVm::Drop(Why::Handled), FromVm::Answer)
            }
            Family::FromWorld => FromVm::World(packet),
            Family::Off => FromVm::Drop(Why::Handled),
        }
    }
}

impl Link {
    /// A link whose own MAC is `gateway`, that hands out IPv4 and IPv6
    /// addresses as `v4` and `v6` say, for a VM whose largest IP packet is
    /// `mtu` bytes.
    ///
    /// `gateway` is the router the VM sees. Its frames, ARP replies,
    /// neighbor and router advertisements, IPv6 link-local address and
    /// DHCPv6 server ID all come from it. Keep it the same across
    /// restarts, so a VM that keeps running keeps a valid ARP entry.
    ///
    /// Returns an error if `gateway` is not a unicast MAC, a lease has an
    /// invalid prefix, or the IPv4 lease has no room for a DHCP server
    /// address.
    pub fn new(
        gateway: Mac,
        v4: Family<Ipv4Addr>,
        v6: Family<Ipv6Addr>,
        mtu: u16,
    ) -> Result<Link, fictionet::Error> {
        if frame::is_group(&gateway) || gateway == [0; 6] {
            return Err(fictionet::Error::msg(
                "the gateway MAC must be a unicast address",
            ));
        }
        if let Family::Serve(lease) = &v4 {
            if lease.addr.prefix > 32 {
                return Err(fictionet::Error::msg("the IPv4 prefix must be at most 32"));
            }
            if addresses::server_id(lease).is_none() {
                return Err(fictionet::Error::msg(
                    "the IPv4 lease needs a gateway, DNS server, or room for a DHCP server",
                ));
            }
        }
        if let Family::Serve(lease) = &v6
            && lease.addr.prefix > 128
        {
            return Err(fictionet::Error::msg("the IPv6 prefix must be at most 128"));
        }
        Ok(Link {
            gateway,
            v4,
            v6,
            mtu,
            vm: None,
        })
    }

    /// The VM's MAC, once its first frame has arrived.
    pub fn vm_mac(&self) -> Option<Mac> {
        self.vm
    }

    /// Decides what to do with one frame from the VM.
    pub fn frame_from_vm<'a>(&mut self, frame: &'a [u8]) -> FromVm<'a> {
        let Some(f) = Frame::parse(frame) else {
            return FromVm::Drop(Why::Malformed);
        };
        if frame.len() > frame::HEADER + self.mtu as usize {
            return FromVm::Drop(Why::TooBig);
        }
        if frame::is_group(&f.src) || f.src == [0; 6] {
            return FromVm::Drop(Why::OtherSource);
        }
        match self.vm {
            None => self.vm = Some(f.src),
            Some(vm) if vm != f.src => return FromVm::Drop(Why::OtherSource),
            Some(_) => {}
        }
        if !frame::is_group(&f.dst) && f.dst != self.gateway {
            return FromVm::Drop(Why::NotForUs);
        }
        match f.ethertype {
            frame::ARP => match frame::arp_reply(f.payload, f.src, self.gateway, self.v4.address())
            {
                Some(reply) => FromVm::Answer(reply),
                None => FromVm::Drop(Why::Handled),
            },
            frame::IPV4 => match frame::ip_packet(frame::IPV4, f.payload) {
                Some(p) => self.ipv4(p, f.src),
                None => FromVm::Drop(Why::Malformed),
            },
            frame::IPV6 => match frame::ip_packet(frame::IPV6, f.payload) {
                Some(p) => self.ipv6(p, f.src),
                None => FromVm::Drop(Why::Malformed),
            },
            _ => FromVm::Drop(Why::OtherType),
        }
    }

    fn ipv4<'a>(&self, p: &'a [u8], vm: Mac) -> FromVm<'a> {
        let Ok(upper) = frame::upper(p) else {
            return FromVm::Drop(Why::Malformed);
        };
        match upper {
            Upper::Udp {
                port: dhcp::SERVER_PORT,
                payload: request,
            } => {
                return self.v4.handle(p, |lease| {
                    let (packet, broadcast) = addresses::dhcp4(lease, self.mtu, request)?;
                    let to = if broadcast { frame::BROADCAST } else { vm };
                    Some(frame::frame(to, self.gateway, frame::IPV4, &packet))
                });
            }
            // The link does not put fragments back together, so it answers no
            // fragmented DHCP request, and lets none past when it owns DHCP.
            // The rest of the request cannot be put together in the world
            // without this first fragment.
            Upper::UdpFragment {
                port: dhcp::SERVER_PORT,
            } if self.v4 != Family::FromWorld => {
                return FromVm::Drop(Why::Handled);
            }
            _ => {}
        }
        // Packets from 0.0.0.0, such as a multicast report sent before the
        // VM has an address, stay on the link: they cannot be answered.
        let src = frame::source_v4(p);
        if src.is_unspecified() && self.v4 != Family::FromWorld {
            return FromVm::Drop(Why::Handled);
        }
        match self.v4.address() {
            Some(own) if src != own => FromVm::Drop(Why::Spoofed),
            _ => FromVm::World(p),
        }
    }

    fn ipv6<'a>(&self, p: &'a [u8], vm: Mac) -> FromVm<'a> {
        let Ok(upper) = frame::upper(p) else {
            return FromVm::Drop(Why::Malformed);
        };
        match upper {
            // The world answers a packet like this with Parameter Problem,
            // so it goes on like any other, unless it hides neighbor
            // discovery, which stays on the link.
            Upper::Problem if frame::problem_hides_neighbor_discovery(p) => {
                return FromVm::Drop(Why::Handled);
            }
            // Neighbor discovery is never fragmented (RFC 6980), and only
            // makes sense on the link.
            Upper::Icmp6 {
                kind,
                fragment: true,
                ..
            } if frame::is_neighbor_discovery(kind) => {
                return FromVm::Drop(Why::Handled);
            }
            Upper::Icmp6 {
                kind: ndp::kind::NEIGHBOR_SOLICITATION,
                msg,
                ..
            } => {
                return match frame::neighbor_advert(p, msg, vm, self.gateway, self.v6.address()) {
                    Some(reply) => FromVm::Answer(reply),
                    None => FromVm::Drop(Why::Handled),
                };
            }
            Upper::Icmp6 {
                kind: ndp::kind::ROUTER_SOLICITATION,
                msg,
                ..
            } => {
                if !matches!(
                    frame::neighbor_discovery(p, msg),
                    Some(ndp::Message::RouterSolicitation(_))
                ) {
                    return FromVm::Drop(Why::Handled);
                }
                return self.v6.handle(p, |_| self.router_advert());
            }
            // Advertisements and redirects only make sense on the link.
            Upper::Icmp6 { kind, .. } if frame::is_neighbor_discovery(kind) => {
                return FromVm::Drop(Why::Handled);
            }
            Upper::Udp {
                port: dhcpv6::SERVER_PORT,
                payload: request,
            } => {
                return self.v6.handle(p, |lease| {
                    let answer = addresses::dhcp6(
                        lease,
                        self.gateway,
                        // Leave room for the IPv6 and UDP headers.
                        usize::from(self.mtu).saturating_sub(40 + 8),
                        request,
                        frame::destination_v6(p).is_multicast(),
                    )?;
                    let packet = frame::udp6(
                        frame::link_local(self.gateway),
                        dhcpv6::SERVER_PORT,
                        frame::source_v6(p),
                        dhcpv6::CLIENT_PORT,
                        &answer,
                    );
                    Some(frame::frame(vm, self.gateway, frame::IPV6, &packet))
                });
            }
            // As for DHCP over IPv4: no answer to a fragment, and none past
            // when the link owns DHCPv6.
            Upper::UdpFragment {
                port: dhcpv6::SERVER_PORT,
            } if self.v6 != Family::FromWorld => {
                return FromVm::Drop(Why::Handled);
            }
            _ => {}
        }
        // Link-scope traffic, such as multicast listener reports, stays on
        // the link, unless the world was left to set up IPv6.
        let src = frame::source_v6(p);
        if self.v6 != Family::FromWorld && (src.is_unspecified() || src.is_unicast_link_local()) {
            return FromVm::Drop(Why::Handled);
        }
        match self.v6.address() {
            Some(own) if src != own => FromVm::Drop(Why::Spoofed),
            _ => FromVm::World(p),
        }
    }

    /// Whether the link hands out IPv6 addresses, and so sends router
    /// advertisements. Cheap, unlike building one with
    /// [`router_advert`](Link::router_advert).
    pub fn advertises(&self) -> bool {
        matches!(self.v6, Family::Serve(_))
    }

    /// A router advertisement frame, when the link hands out IPv6 addresses.
    pub fn router_advert(&self) -> Option<Vec<u8>> {
        let Family::Serve(lease) = &self.v6 else {
            return None;
        };
        let ra = addresses::router_advert(lease, self.mtu, self.gateway);
        let (dst, _) = frame::destination(&ra, self.vm, None)?;
        Some(frame::frame(dst, self.gateway, frame::IPV6, &ra))
    }

    /// The Ethernet header for a packet from the world, or `None` to drop
    /// it: it is not IPv4 or IPv6, is longer than the MTU, or is unicast
    /// before the VM's MAC is known.
    pub fn to_vm(&self, packet: &[u8]) -> Option<[u8; frame::HEADER]> {
        if packet.len() > self.mtu as usize {
            return None;
        }
        let subnet = match &self.v4 {
            Family::Serve(lease) => Some((lease.addr.addr, lease.addr.prefix)),
            _ => None,
        };
        let (dst, ethertype) = frame::destination(packet, self.vm, subnet)?;
        Some(frame::header(dst, self.gateway, ethertype))
    }
}

