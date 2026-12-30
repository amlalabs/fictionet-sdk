//! What the tests share: a router with its devices, and packets and frames
//! made by hand.

mod changes;
mod errors;
mod ethernet;
mod flows;
mod forward;
mod full;
mod host;
mod making;
mod options;
mod programs;
mod rule;
mod solicitation;

use std::collections::VecDeque;

use fictionet_core::{Address, Cidr};
use fictionet_net::Route;
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::time::Instant;
use fictionet_router::{Error, LinkSecrets, OwnedRouter, Port, Router, Rule, Slot};

/// A device that keeps what is sent, and takes no more than `room` frames.
#[derive(Clone)]
pub struct Wire {
    medium: Medium,
    mtu: usize,
    pub room: usize,
    pub received: VecDeque<Vec<u8>>,
    pub sent: Vec<Vec<u8>>,
    writing: Vec<u8>,
}

impl Wire {
    /// A device for IP packets of up to `mtu` octets.
    pub const fn new(medium: Medium, mtu: usize) -> Self {
        Self {
            medium,
            mtu,
            room: usize::MAX,
            received: VecDeque::new(),
            sent: Vec::new(),
            writing: Vec::new(),
        }
    }
}

impl Device for Wire {
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: self.medium,
            max_transmission_unit: match self.medium {
                Medium::Ethernet => self.mtu + 14,
                Medium::Ip => self.mtu,
            },
            loopback: false,
        }
    }

    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.received.front().map(Vec::as_slice)
    }

    fn release(&mut self) {
        self.received.pop_front();
    }

    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        if self.sent.len() >= self.room {
            return None;
        }
        self.writing = vec![0xaa; len];
        Some(&mut self.writing)
    }

    fn send(&mut self) {
        self.sent.push(std::mem::take(&mut self.writing));
    }
}

/// The IPv6 address `fd00:net::host`.
pub const fn ula(net: u16, host: u64) -> u128 {
    (0xfd00 << 112) | ((net as u128) << 96) | host as u128
}

/// The router's own hardware address on port `at`.
pub const fn station(at: u8) -> [u8; 6] {
    [2, 0, 0, 0, 1, at]
}

/// The router's IPv6 link-local address on Ethernet ports.
pub const LINK_LOCAL: u128 = (0xfe80 << 112) | 1;

pub const fn v6(address: u128) -> Address {
    Address::V6(address.to_be_bytes())
}

pub const fn v4([a, b, c, d]: [u8; 4]) -> Address {
    Address::V4([a, b, c, d])
}

pub fn cidr(address: Address, length: u8) -> Cidr {
    Cidr::new(address, length).unwrap()
}

/// The addresses of port `at`: 10.0.at.1/24; where IPv6 fits, `fd00:at::1/32`;
/// and on Ethernet a link-local one.
pub fn addresses(wire: &Wire, at: u8) -> Vec<Cidr> {
    let mut all = vec![cidr(v4([10, 0, at, 1]), 24)];
    if wire.mtu >= 1280 {
        all.push(cidr(v6(ula(at.into(), 1)), 32));
    }
    if wire.medium == Medium::Ethernet {
        all.push(cidr(v6(LINK_LOCAL), 64));
    }
    all
}

pub const fn link_secrets(at: u8) -> LinkSecrets {
    LinkSecrets {
        neighbor_times: [at; 32],
        duplicate_address_nonces: [at + 100; 32],
    }
}

pub const fn hardware(medium: Medium, at: u8) -> HardwareAddress {
    match medium {
        Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress(station(at))),
        Medium::Ip => HardwareAddress::Ip,
    }
}

pub fn port(wire: Wire, at: u8) -> Port<Wire> {
    let hardware = hardware(wire.medium, at);
    let addresses = addresses(&wire, at);
    Port::new(wire, hardware, link_secrets(at), &addresses).unwrap()
}

/// The route to `to` through the machine `via` on `port`.
pub const fn route(port: usize, to: Cidr, via: Address) -> (usize, Route) {
    let route = Route {
        cidr: to,
        via_router: via,
        preferred_until: None,
        expires_at: None,
    };
    (port, route)
}

/// A router under test.
#[derive(Clone)]
pub struct Rig<R = ()> {
    pub router: OwnedRouter<Wire, R>,
}

/// A router with a port for each of `links`, in which eight packets can wait.
pub fn rig_with<R: Rule>(
    links: &[(Medium, usize)],
    routes: Vec<(usize, Route)>,
    rule: R,
) -> Rig<R> {
    let wires = links.iter().map(|&(medium, mtu)| Wire::new(medium, mtu));
    let ports = (0u8..).zip(wires).map(|(at, w)| port(w, at)).collect();
    let slots = vec![Slot::EMPTY; 9];
    Rig {
        router: Router::builder(ports, slots)
            .routes(routes)
            .rule(rule)
            .build()
            .unwrap(),
    }
}

pub fn rig(links: &[(Medium, usize)], routes: Vec<(usize, Route)>) -> Rig {
    rig_with(links, routes, ())
}

pub const fn at_ms(ms: u64) -> Instant {
    Instant::from_millis(ms as i64)
}

impl<R: Rule> Rig<R> {
    /// The device of `port`.
    pub fn wire(&mut self, port: usize) -> &mut Wire {
        self.router.device_mut(port).unwrap()
    }

    /// Polls as a program does until the router has nothing more to do at
    /// `ms`, and gives what it sent, with the port of each.
    pub fn poll(&mut self, ms: u64) -> Vec<(usize, Vec<u8>)> {
        let now = at_ms(ms);
        let mut sent = Vec::new();
        for _ in 0..100 {
            self.router.poll(now);
            for port in 0..9 {
                if let Some(wire) = self.router.device_mut(port) {
                    sent.extend(wire.sent.drain(..).map(|frame| (port, frame)));
                }
            }
            if self.router.poll_at(now) != Some(now) {
                return sent;
            }
        }
        panic!("the router asks to be polled at once for ever");
    }

    /// Gives the router `frame` on `port` at `ms`.
    pub fn give(&mut self, ms: u64, port: usize, frame: &[u8]) -> Vec<(usize, Vec<u8>)> {
        self.wire(port).received.push_back(frame.to_vec());
        self.poll(ms)
    }

    /// What the router sends for the packet `p` on `port`.
    pub fn answers(&mut self, port: usize, p: &[u8]) -> Vec<(usize, Vec<u8>)> {
        self.give(0, port, p)
    }
}

/// The Internet checksum of `bytes`.
pub fn checksum(bytes: &[u8]) -> u16 {
    let mut sum: u32 = bytes
        .chunks(2)
        .map(|pair| u32::from(pair[0]) << 8 | u32::from(*pair.get(1).unwrap_or(&0)))
        .sum();
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

/// The checksum of an `ICMPv6` message with its pseudo-header.
pub fn checksum6(source: &[u8], destination: &[u8], message: &[u8]) -> u16 {
    let mut bytes = [source, destination].concat();
    bytes.extend((message.len() as u32).to_be_bytes());
    bytes.extend([0, 0, 0, 58]);
    bytes.extend(message);
    checksum(&bytes)
}

/// Sets the header checksum of the IPv4 packet `p`.
pub fn seal(p: &mut [u8]) {
    let header = usize::from(p[0] & 15) * 4;
    p[10..12].fill(0);
    let sum = checksum(&p[..header]);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
}

/// An IPv4 UDP packet of `len` octets in all with these flags and TTL.
pub fn packet4(from: [u8; 4], to: [u8; 4], len: usize, flags: u16, ttl: u8) -> Vec<u8> {
    let mut p: Vec<u8> = (0..len).map(|at| at as u8).collect();
    p[0] = 0x45;
    p[1] = 0;
    p[2..4].copy_from_slice(&(len as u16).to_be_bytes());
    p[4..6].copy_from_slice(&0x1234u16.to_be_bytes());
    p[6..8].copy_from_slice(&flags.to_be_bytes());
    p[8] = ttl;
    p[9] = 17;
    p[12..16].copy_from_slice(&from);
    p[16..20].copy_from_slice(&to);
    seal(&mut p);
    p
}

/// An IPv6 UDP packet of `len` octets in all with this Hop Limit.
pub fn packet6(from: u128, to: u128, len: usize, hops: u8) -> Vec<u8> {
    let mut p: Vec<u8> = (0..len).map(|at| at as u8).collect();
    p[..4].copy_from_slice(&[0x60, 0, 0, 0]);
    p[4..6].copy_from_slice(&((len - 40) as u16).to_be_bytes());
    p[6] = 17;
    p[7] = hops;
    p[8..24].copy_from_slice(&from.to_be_bytes());
    p[24..40].copy_from_slice(&to.to_be_bytes());
    p
}

/// The packet `p` as a router passes it on: one hop less.
pub fn one_hop_on(p: &[u8]) -> Vec<u8> {
    let mut p = p.to_vec();
    if p[0] >> 4 == 4 {
        p[8] -= 1;
        seal(&mut p);
    } else {
        p[7] -= 1;
    }
    p
}

/// The packet `p` as an echo request, with its checksum.
pub fn echo_request(mut p: Vec<u8>) -> Vec<u8> {
    if p[0] >> 4 == 4 {
        p[9] = 1;
        seal(&mut p);
        p[20..24].copy_from_slice(&[8, 0, 0, 0]);
        let sum = checksum(&p[20..]);
        p[22..24].copy_from_slice(&sum.to_be_bytes());
    } else {
        p[6] = 58;
        p[40..44].copy_from_slice(&[128, 0, 0, 0]);
        let sum = checksum6(&p[8..24], &p[24..40], &p[40..]);
        p[42..44].copy_from_slice(&sum.to_be_bytes());
    }
    p
}

pub const IP: (Medium, usize) = (Medium::Ip, 1500);
pub const ETHERNET: (Medium, usize) = (Medium::Ethernet, 1500);
pub const A: [u8; 4] = [10, 0, 0, 9];
pub const B: [u8; 4] = [10, 0, 1, 9];
pub const A6: u128 = ula(0, 9);
pub const B6: u128 = ula(1, 9);
