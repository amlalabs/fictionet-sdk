//! [`Lan`]: an IP LAN that joins machines on one subnet.

use std::net::{IpAddr, Ipv4Addr};

use fictionet::Packet;
use fictionet::stdlib::network::ip;
use fictionet::time::Instant;
use fictionet_buf::{Fork, Table};

use super::super::route::Prefix;
use super::{Element, Ending, Out, Plug, Role, Room};

/// An IP LAN: an element that joins machines on one subnet, each a plug in
/// [`Role::Member`] at its address, with one plug in [`Role::Gateway`] as
/// the way out.
///
/// A unicast packet goes to the member at its destination. A unicast
/// packet for an address outside the subnet goes to the gateway, when
/// there is one. Broadcast and multicast packets are flooded to every
/// member but the sender, in address order, and never reach the gateway.
/// The packets themselves are unchanged: the LAN does not lower their TTL
/// or hop limit.
///
/// A LAN carries one address family, its subnet's. On an IPv4 LAN the
/// subnet's broadcast address, `255.255.255.255` and every multicast
/// address are flooded; on an IPv6 LAN every multicast address is. The
/// network address of a `/30` or shorter subnet is an ordinary address,
/// and a `/31` or `/32` has no broadcast address (RFC 3021). Packets of
/// the other family are dropped. A link-local address (`169.254.0.0/16`,
/// `fe80::/10`) is on the LAN whatever its subnet: a packet for one goes
/// to the member with exactly that address, or is dropped, and never to
/// the gateway.
///
/// A member's address must be a unicast address of the subnet, and an
/// address has one member: a member at an address taken already replaces
/// the old one, which is unplugged. A LAN has one gateway, replaced the
/// same way.
#[derive(Fork)]
pub struct Lan {
    subnet: Prefix,
    /// Each member's address and plug.
    by_addr: Table<IpAddr, Plug>,
    /// Each member's plug and address.
    by_plug: Table<Plug, IpAddr>,
    gateway: Option<Plug>,
}

impl Lan {
    /// A LAN on `subnet`, with no members.
    pub fn new(subnet: Prefix) -> Lan {
        Lan {
            subnet: subnet.canonical(),
            by_addr: Table::default(),
            by_plug: Table::default(),
            gateway: None,
        }
    }

    /// Its subnet.
    pub fn subnet(&self) -> Prefix {
        self.subnet
    }

    /// Whether a member of a LAN on `subnet` may have `addr`: a unicast
    /// address of the subnet.
    pub fn takes(subnet: Prefix, addr: IpAddr) -> bool {
        let subnet = subnet.canonical();
        subnet.contains(addr) && !addr.is_unspecified() && !floods(subnet, addr)
    }
}

impl Element for Lan {
    fn forward(&mut self, _: Instant, from: Plug, packet: Packet, _: &mut Room<'_>, out: &mut Out) {
        let Some(dst) = ip::destination(&packet) else {
            return;
        };
        if dst.is_ipv4() != self.subnet.addr.is_ipv4() {
            return;
        }
        if floods(self.subnet, dst) {
            for (_, &plug) in self.by_addr.iter() {
                if plug != from {
                    out.send(plug, packet.clone());
                }
            }
        } else if self.subnet.contains(dst) || link_local(dst) {
            if let Some(&to) = self.by_addr.get(&dst)
                && to != from
            {
                out.send(to, packet);
            }
        } else if let Some(to) = self.gateway
            && to != from
        {
            out.send(to, packet);
        }
    }

    fn plug(&mut self, plug: Plug, role: Role, out: &mut Out) -> bool {
        match role {
            Role::Member(addr) => {
                if !Lan::takes(self.subnet, addr) {
                    return false;
                }
                if let Some(old) = self.by_addr.insert(addr, plug) {
                    self.by_plug.remove(&old);
                    out.unplug(old);
                }
                self.by_plug.insert(plug, addr);
                true
            }
            Role::Gateway => {
                if let Some(old) = self.gateway.replace(plug) {
                    out.unplug(old);
                }
                true
            }
            Role::Route(_) | Role::Fallback | Role::Attachment => false,
        }
    }

    fn closed(&mut self, _: Instant, plug: Plug, _: &Ending) {
        if let Some(addr) = self.by_plug.remove(&plug) {
            self.by_addr.remove(&addr);
        } else if self.gateway == Some(plug) {
            self.gateway = None;
        }
    }
}

/// Whether a packet for `dst` is flooded to every member of `subnet`: the
/// subnet's broadcast address, the limited broadcast or a multicast address
/// of the subnet's family.
fn floods(subnet: Prefix, dst: IpAddr) -> bool {
    match (subnet.addr, dst) {
        (IpAddr::V4(_), IpAddr::V4(dst)) => {
            dst.is_multicast() || dst == Ipv4Addr::BROADCAST || Some(dst) == subnet.broadcast()
        }
        (IpAddr::V6(_), IpAddr::V6(dst)) => dst.is_multicast(),
        _ => false,
    }
}

/// Whether `addr` is link-local (`169.254.0.0/16` or `fe80::/10`).
fn link_local(addr: IpAddr) -> bool {
    match addr {
        IpAddr::V4(a) => a.is_link_local(),
        IpAddr::V6(a) => a.is_unicast_link_local(),
    }
}

