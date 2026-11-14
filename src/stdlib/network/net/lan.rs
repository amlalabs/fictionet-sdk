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

#[cfg(test)]
mod tests {
    use super::*;

    fn prefix(text: &str) -> Prefix {
        text.parse::<Prefix>().unwrap().canonical()
    }

    fn addr(text: &str) -> IpAddr {
        text.parse().unwrap()
    }

    /// A bare IPv4 header, protocol 253 (for experiments), no payload.
    fn v4(src: [u8; 4], dst: [u8; 4]) -> Packet {
        let mut p = vec![0x45, 0, 0, 20, 0, 0, 0, 0, 64, 253, 0, 0];
        p.extend_from_slice(&src);
        p.extend_from_slice(&dst);
        Packet::new(p)
    }

    /// A broadcast or multicast goes to the members in address order,
    /// whatever order they joined in, never back to the sender, and never
    /// to the gateway.
    #[test]
    fn a_lan_floods_in_address_order() {
        super::super::tests::with_room(|room| {
            let mut lan = Lan::new(prefix("10.0.0.0/24"));
            let mut out = Out::default();
            let joined = [40u8, 10, 30, 20, 50];
            for (n, last) in joined.into_iter().enumerate() {
                let member = Role::Member(Ipv4Addr::new(10, 0, 0, last).into());
                assert!(lan.plug(Plug(n as u32), member, &mut out));
            }
            let gateway = Plug(joined.len() as u32);
            assert!(lan.plug(gateway, Role::Gateway, &mut out));
            let sender = Plug(2);
            for dst in [[255; 4], [10, 0, 0, 255], [224, 0, 0, 1]] {
                let mut out = Out::default();
                let packet = v4([10, 0, 0, 30], dst);
                lan.forward(Instant::ZERO, sender, packet, room, &mut out);
                let order: Vec<u8> = out
                    .sent
                    .iter()
                    .map(|(plug, _)| joined[plug.0 as usize])
                    .collect();
                let mut expected: Vec<u8> = joined.into_iter().filter(|&n| n != 30).collect();
                expected.sort_unstable();
                assert_eq!(order, expected, "{dst:?}");
            }
        });
    }

    #[test]
    fn broadcast_and_multicast_addresses_flood() {
        let lan24 = prefix("192.168.56.0/24");
        assert!(floods(lan24, addr("192.168.56.255")));
        assert!(floods(lan24, addr("255.255.255.255")));
        assert!(floods(lan24, addr("224.0.0.252")));
        assert!(floods(lan24, addr("239.255.255.250")));
        assert!(
            !floods(lan24, addr("192.168.56.0")),
            "the network address is an ordinary address"
        );
        assert!(!floods(lan24, addr("192.168.56.10")));
        assert!(
            !floods(lan24, addr("192.168.57.255")),
            "another subnet's broadcast is unicast here"
        );
        assert!(
            !floods(lan24, addr("ff02::1:3")),
            "the other family never floods"
        );
        // A /31 or /32 has no broadcast address.
        assert!(!floods(prefix("10.0.0.0/31"), addr("10.0.0.1")));
        assert!(!floods(prefix("10.0.0.1/32"), addr("10.0.0.1")));
        assert!(floods(prefix("10.0.0.0/31"), addr("255.255.255.255")));
        assert_eq!(prefix("0.0.0.0/0").broadcast(), Some(Ipv4Addr::BROADCAST));
        // A length past the address is the whole address, so no shift
        // reaches 32.
        let long = Prefix {
            addr: addr("10.0.0.1"),
            len: 40,
        }
        .canonical();
        assert_eq!(long, prefix("10.0.0.1/32"));
        assert!(!floods(long, addr("10.0.0.1")));
        let lan6 = prefix("fd00::/64");
        assert!(floods(lan6, addr("ff02::1:3")));
        assert!(!floods(lan6, addr("fd00::1")));
        assert!(!floods(lan6, addr("224.0.0.252")));
    }

    /// A member's address is a unicast address of the subnet: not outside
    /// it, not its broadcast or a multicast address, not the unspecified
    /// address, and not of the other family. The network address of a
    /// `/24` is an ordinary one.
    #[test]
    fn member_addresses_are_unicast_in_the_subnet() {
        let subnet = prefix("192.168.56.0/24");
        for bad in [
            "192.168.57.1",
            "192.168.56.255",
            "255.255.255.255",
            "224.0.0.252",
            "0.0.0.0",
            "fd00::1",
        ] {
            assert!(!Lan::takes(subnet, addr(bad)), "{bad}");
        }
        assert!(Lan::takes(subnet, addr("192.168.56.0")));
        assert!(Lan::takes(subnet, addr("192.168.56.7")));
    }
}
