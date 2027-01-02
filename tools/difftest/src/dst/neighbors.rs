//! The neighbors of a host that runs alone, on a slow device.

use std::net::IpAddr;

use super::frames;
use super::judge::TENTATIVE_US;
use crate::scenarios::{SUBJECT_MAC, subject_ip};
use crate::stack::Stack;
use crate::wire::{self, Packet, Transport};

/// Every frame of the neighbors comes from this address.
pub(super) const NEIGHBOR_MAC: [u8; 6] = [0x02, 0, 0, 0, 0, 0xcc];
/// The port everything goes to.
pub(super) const PORT: u16 = 9;

/// The address of neighbor `n`.
pub(super) fn neighbor(v6: bool, n: u8) -> IpAddr {
    if v6 {
        IpAddr::from([0xfd00, 0, 0, 0, 0, 0, 1, u16::from(n)])
    } else {
        IpAddr::from([10, 0, 0, 100 + n])
    }
}

/// A Neighbor Discovery message of `from` about `target`, with its link
/// address in the option `option` (RFC 4861 4.3, 4.4, 4.6.1).
fn discovery(from: IpAddr, kind: u8, flags: u32, target: IpAddr, option: u8) -> Vec<u8> {
    let IpAddr::V6(target) = target else {
        return Vec::new();
    };
    let to = subject_ip(true);
    let body = [&target.octets()[..], &[option, 1], &NEIGHBOR_MAC].concat();
    let message = frames::icmp(from, to, (kind, 0), flags, &body);
    let mut packet = frames::ip_packet(from, to, 58, &message, frames::Ip4::default());
    packet[7] = 255;
    frames::ethernet(NEIGHBOR_MAC, SUBJECT_MAC, &packet)
}

/// The link address of `from`: its answer, or its own question for the
/// host's, which tells it too (RFC 826, RFC 4861 7.2.3).
pub(super) fn link_address(from: IpAddr, asks: bool) -> Vec<u8> {
    let (IpAddr::V4(ip), IpAddr::V4(host)) = (from, subject_ip(false)) else {
        return if asks {
            discovery(from, 135, 0, subject_ip(true), 1)
        } else {
            discovery(from, 136, 0x6000_0000, from, 2)
        };
    };
    let mut frame = wire::build_arp_reply(NEIGHBOR_MAC, ip.octets(), SUBJECT_MAC, host.octets());
    frame[21] = if asks { 1 } else { 2 };
    frame
}

/// The neighbor whose link address the host asks for in `frame`.
pub(super) fn asked_for(frame: &[u8]) -> Option<IpAddr> {
    match wire::parse(frame)?.packet {
        Packet::Arp { op: 1, target, .. } => Some(target),
        Packet::Ip(ip) => {
            let Transport::Icmp {
                kind: 135, body, ..
            } = ip.transport
            else {
                return None;
            };
            let target: [u8; 16] = body.get(4..20)?.try_into().ok()?;
            Some(IpAddr::from(target))
        }
        _ => None,
    }
}

/// Has the first `known` neighbors tell `host` their link addresses, and
/// gives the time then: an IPv6 address is tested first.
pub(super) fn meet(v6: bool, known: u8, host: &mut dyn Stack) -> i64 {
    let mut now = 0;
    while now < TENTATIVE_US {
        host.poll(now, &mut Vec::new());
        now = host
            .poll_at(now)
            .map_or(TENTATIVE_US, |t| t.clamp(now + 1, TENTATIVE_US));
    }
    for n in 0..known {
        host.receive(link_address(neighbor(v6, n), true));
        host.poll(now, &mut Vec::new());
    }
    now
}
