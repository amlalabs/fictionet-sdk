#![no_std]
//! The Ethernet link of one host interface: RFC 894 and RFC 2464 framing,
//! RFC 826 address resolution with RFC 1122 2.3's rules, and a host's IPv6
//! Neighbor Discovery (RFC 4861) and address autoconfiguration (RFC 4862).
//!
//! Below, the link takes and gives frames ([`fictionet_interface_frames`]).
//! Above, it takes what IP sends and gives IP what arrived, as the records
//! of [`fictionet_interface_packets`]: IP hands down each datagram with the
//! next hop it chose and its TOS, reachability advice, addresses to install
//! or withdraw, and advice that delivery to a neighbor fails; the link hands
//! up each IP packet with how its frame was addressed, what became of each
//! address, and each packet whose next hop could not be resolved.
//!
//! The caller provides all memory when the link is built: its rows, the
//! buckets of its index and its timer heap, and the network's packet pool,
//! from which the link takes the packets it makes. Nothing is allocated
//! after that, and packets move by handle, never copied. No step costs more
//! as the neighbors grow: a neighbor is found by one hash, and each timer is
//! one heap entry.
//!
//! See [`Link`].

mod addresses;
mod discovery;
mod groups;
mod ipv4;
mod machine;
mod neighbors;
mod rows;
mod setup;
mod table;
mod wire;

#[cfg(test)]
extern crate std;
#[cfg(test)]
mod tests;

pub use machine::Link;
pub use rows::Row;
pub use setup::{ArpAging, Autoconfigure, Config, Identifier, Loopback, Mac};
pub use table::Timer;
pub use wire::{ARP, BROADCAST, IPV4, IPV6, decode, encode};

use fictionet_interface_packets::{
    AddressReport, AddressRequest, AddressUnreachable, Confirm, DeliveryProblem, Frame, IpInput,
    LinkParameters, Membership,
};

/// What the link gives IP.
#[derive(Debug)]
pub enum ToIp<P> {
    /// A received IP packet, with how its frame was addressed (RFC 1122
    /// 2.4).
    Packet(IpInput<P>),
    /// What became of one of the interface's addresses (RFC 4862 5.4,
    /// 5.5.4).
    Address(AddressReport),
    /// A packet whose next hop's address could not be resolved (RFC 4861
    /// 7.2.2).
    Unreachable(AddressUnreachable<P>),
    /// The link MTU and `CurHopLimit`, whenever either changes (RFC 4861
    /// 6.3.2, 6.3.4).
    Parameters(LinkParameters),
}

/// What IP gives the link.
#[derive(Debug)]
pub enum FromIp<P> {
    /// A datagram to send to the next hop IP chose, with its TOS (RFC 1122
    /// 2.4).
    Send(Frame<P>),
    /// Upper-layer advice that a neighbor is reachable (RFC 4861 7.3.1).
    Confirm(Confirm),
    /// An IPv6 address to put on the interface or take off it (RFC 4862
    /// 5.4).
    Address(AddressRequest),
    /// Advice that delivery to a neighbor fails (RFC 1122 2.3.2.1 (4)).
    Problem(DeliveryProblem),
    /// A multicast group to deliver, or to stop delivering (RFC 1112 7.3).
    Membership(Membership),
}

/// The all-nodes multicast address (RFC 4291 2.7.1).
pub const ALL_NODES: u128 = fictionet_proto_link::ndp::ALL_NODES;
/// The all-routers multicast address (RFC 4291 2.7.1).
pub const ALL_ROUTERS: u128 = fictionet_proto_link::ndp::ALL_ROUTERS;

/// An address's solicited-node multicast group: `FF02:0:0:0:0:1:FF00::/104`
/// and the address's low 24 bits (RFC 4291 2.7.1).
#[must_use]
pub const fn solicited_node(address: u128) -> u128 {
    0xff02_0000_0000_0000_0000_0001_ff00_0000 | (address & 0x00ff_ffff)
}

/// The Ethernet address of an IPv6 multicast address: 33-33 and its last
/// four octets (RFC 2464 section 7).
#[must_use]
pub const fn multicast_mac(address: u128) -> Mac {
    let octets = address.to_be_bytes();
    [0x33, 0x33, octets[12], octets[13], octets[14], octets[15]]
}

/// The Interface Identifier of an Ethernet interface from its built-in
/// address (RFC 2464 section 4).
///
/// It is the first three octets, then FFFE, then
/// the last three, with the Universal/Local bit, the next-to-lowest bit of
/// the first octet, complemented.
#[must_use]
pub const fn interface_identifier(mac: Mac) -> [u8; 8] {
    [
        mac[0] ^ 2,
        mac[1],
        mac[2],
        0xff,
        0xfe,
        mac[3],
        mac[4],
        mac[5],
    ]
}

/// The link-local address of an interface identifier: `FE80::/64` and the
/// identifier (RFC 4862 5.3; RFC 2464 section 5).
#[must_use]
pub const fn link_local_address(interface_id: [u8; 8]) -> u128 {
    let mut address = 0xfe80_u128 << 112;
    let mut at = 0;
    while at < 8 {
        address |= (interface_id[at] as u128) << (56 - 8 * at);
        at += 1;
    }
    address
}

/// Whether an IPv6 address is multicast (RFC 4291 2.7).
#[must_use]
pub const fn is_multicast(address: u128) -> bool {
    address >> 120 == 0xff
}

/// Whether an IPv6 address is link-local unicast, `FE80::/10` (RFC 4291
/// 2.5.6).
#[must_use]
pub const fn is_link_local(address: u128) -> bool {
    address >> 118 == 0x3fa
}
