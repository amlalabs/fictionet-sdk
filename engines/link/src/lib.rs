#![no_std]
//! Ethernet address resolution for one host interface.
// Aeneas translation limits (CONTRIBUTING.md, Lints).
#![allow(
    clippy::question_mark,
    reason = "Option's Try implementation translates to axioms"
)]
#![allow(
    clippy::manual_map,
    reason = "the port uses named steps instead of closure adapters"
)]
#![allow(
    clippy::manual_range_contains,
    reason = "RangeInclusive::contains translates to an axiom"
)]
#![allow(
    clippy::redundant_pattern_matching,
    reason = "Result::is_err translates to an axiom"
)]

extern crate alloc;
#[cfg(test)]
extern crate std;
#[cfg(test)]
mod tests;

use alloc::vec::Vec;
use fictionet_core::Queue;

mod arp;
mod autoconf;
pub mod draw;
pub mod engine;
pub mod layer;
pub mod neighbor;
pub mod ordered;
mod routing;
pub mod types;

pub use engine::Link;
pub use layer::{Command, Host, IpAddress, IpInput, LinkCast, Next, UpItem, Wire, WireContent};
pub use types::{Action, Config, Content, Datagram, Output, Packet4, Packet6};

/// ARP cache aging policy.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArpAging {
    Timeout,
    Poll(u64),
    Advice,
}

/// Configuration for the link host.
pub struct InitialConfig {
    pub mac: [u8; 6],
    pub ipv4: Vec<[u8; 4]>,
    pub arp_timeout: u64,
    pub arp_aging: ArpAging,
    pub arp_request_interval: u64,
    pub arp_poll_interval: u64,
    pub arp_queue_capacity: usize,
    pub arp_request_hardware: [u8; 6],
    pub interface_id: [u8; 8],
    pub hardware_derived_id: bool,
    pub dad_transmits: u32,
    pub multicast_loopback: bool,
    pub autoconfigure: bool,
    pub default_hop_limit: u8,
    pub queue_capacity: usize,
    pub rs_limit: u8,
    pub router_capacity: usize,
    pub prefix_capacity: usize,
    pub slaac_capacity: usize,
    pub work_capacity: usize,
    pub output_capacity: usize,
    pub manual_mtu: Option<u16>,
    pub idle_retention: u64,
}

/// Bounded draws supplied by the host's random source.
pub struct InitialDraws {
    pub reachable: u16,
    pub router_solicitation: u16,
    pub dad: u16,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitialEvent {
    Listen([u8; 16]),
    Join([u8; 16]),
    Assigned([u8; 16]),
}

/// The address, timing, and membership portion of the initial host state.
pub struct Initial {
    pub config: InitialConfig,
    pub link_local: [u8; 16],
    pub dad_pending: bool,
    pub dad_due: u16,
    pub reachable_time: u32,
    pub rs_due: u16,
    pub hop_limit: u8,
    pub link_mtu: u16,
    pub events: Queue<InitialEvent, 5>,
}

/// Build initial address lifecycle and membership requests. Every initial
/// event fits in five slots, including the case with DAD disabled.
pub fn initial(config: InitialConfig, draws: InitialDraws) -> Initial {
    let link_local = link_local_address(config.interface_id);
    let group = solicited_node(link_local);
    let all_nodes = [0xff, 0x02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];
    let mut events = Queue::new();
    let _ = events.push(InitialEvent::Listen(all_nodes));
    let _ = events.push(InitialEvent::Join(all_nodes));
    let _ = events.push(InitialEvent::Listen(group));
    let dad_pending = config.dad_transmits != 0;
    if !dad_pending {
        let _ = events.push(InitialEvent::Join(group));
        let _ = events.push(InitialEvent::Assigned(link_local));
    }
    let reachable_draw = if draws.reachable <= 30000 {
        draws.reachable
    } else {
        30000
    };
    let rs_due = if draws.router_solicitation <= 1000 {
        draws.router_solicitation
    } else {
        1000
    };
    let dad_due = if dad_pending {
        if draws.dad <= 1000 { draws.dad } else { 1000 }
    } else {
        0
    };
    let link_mtu = config.manual_mtu.unwrap_or(1500);
    Initial {
        link_local,
        dad_pending,
        dad_due,
        reachable_time: 15000 + reachable_draw as u32,
        rs_due,
        hop_limit: config.default_hop_limit,
        link_mtu,
        events,
        config,
    }
}

/// Form an address's solicited-node group (RFC 4291 section 2.7.1).
pub fn solicited_node(address: [u8; 16]) -> [u8; 16] {
    [
        0xff,
        0x02,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        1,
        0xff,
        address[13],
        address[14],
        address[15],
    ]
}

/// `Link.Nd.interfaceIdentifier`: the Interface Identifier of an Ethernet
/// interface from its built-in address (RFC 2464 section 4). The first
/// three octets, then FFFE, then the last three, with the Universal/Local
/// bit, the next-to-lowest bit of the first octet, complemented.
pub const fn interface_identifier(mac: [u8; 6]) -> [u8; 8] {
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

/// Form the IPv6 link-local address by appending the interface identifier
/// to FE80::/64 (RFC 2464 section 5).
pub fn link_local_address(interface_id: [u8; 8]) -> [u8; 16] {
    [
        0xfe,
        0x80,
        0,
        0,
        0,
        0,
        0,
        0,
        interface_id[0],
        interface_id[1],
        interface_id[2],
        interface_id[3],
        interface_id[4],
        interface_id[5],
        interface_id[6],
        interface_id[7],
    ]
}
