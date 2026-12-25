//! The machines on both links of a router: they answer its ARP requests and
//! Neighbor Solicitations, and see what it sends.

use fictionet_difftest_guest::GUEST_V4;

use super::machine::{Machine, STATIONS, Sent};
use super::packets::{V4, V6, frame};
use crate::wire::build_arp_reply;

/// The IPv4 address of the host `at` on a link.
pub const fn host4(port: usize, at: u8) -> [u8; 4] {
    [10, port as u8, 0, at]
}

/// The IPv6 address of the host `at` on a link.
pub const fn host6(port: usize, at: u8) -> [u8; 16] {
    let mut ip = [0; 16];
    ip[0] = 0xfd;
    ip[3] = port as u8;
    ip[15] = at;
    ip
}

/// The Ethernet address of the host with the address `ip` on a link.
pub fn station(port: usize, ip: &[u8]) -> [u8; 6] {
    let kind = if ip.len() == 4 { 0x10 } else { 0x60 };
    let tail = &ip[ip.len() - 4..];
    [2, kind | port as u8, tail[0], tail[1], tail[2], tail[3]]
}

/// Whether a host has the address `ip`: all but the router and the hosts 200
/// to 220 are there.
pub fn is_there(ip: &[u8]) -> bool {
    let at = ip[ip.len() - 1];
    (at != 0) & (at != GUEST_V4[3]) & (at != 255) & !(200..=220).contains(&at)
}

/// What a router sent for itself to find its neighbors or tell them of it.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Talk {
    /// It asks for the Ethernet address of this one.
    Asks(Vec<u8>),
    /// It answers for its own address, or joins a group, or tests an address.
    Other,
}

/// Whether `frame` is ARP, Neighbor Discovery other than a Redirect, or a
/// group membership report.
pub fn talk(frame: &[u8]) -> Option<Talk> {
    match frame.get(12..14)? {
        [8, 6] if frame.get(20..22)? == [0, 1] => Some(Talk::Asks(frame.get(38..42)?.to_vec())),
        [8, 6] => Some(Talk::Other),
        [8, 0] if frame.get(23) == Some(&2) => Some(Talk::Other),
        [0x86, 0xdd] => {
            let source = frame.get(22..38)?;
            let is_routers = (source[15] == GUEST_V4[3]) | (source[11..13] == [0xff, 0xfe]);
            if !is_routers && source != [0; 16] {
                return None;
            }
            // A membership report has a Hop-by-Hop header of eight octets.
            match (frame[20], *frame.get(54)?, *frame.get(62)?) {
                (58, 135, _) if is_routers => Some(Talk::Asks(frame.get(62..78)?.to_vec())),
                (58, 133..=136, _) | (0, 58, 143) => Some(Talk::Other),
                _ => None,
            }
        }
        _ => None,
    }
}

/// The answer of the host `ip` to the request `asked` on a link.
fn answer(port: usize, asked: &[u8], ip: &[u8]) -> Vec<u8> {
    let mac = station(port, ip);
    if let Ok(ip) = ip.try_into() {
        let from: [u8; 6] = asked[22..28].try_into().expect("six octets");
        let source = asked[28..32].try_into().expect("four octets");
        return build_arp_reply(mac, ip, from, source);
    }
    let ip: [u8; 16] = ip.try_into().expect("an IPv6 address");
    let source: [u8; 16] = asked[22..38].try_into().expect("an IPv6 address");
    let message = [&[136, 0, 0, 0, 0x60, 0, 0, 0][..], &ip, &[2, 1], &mac].concat();
    let mut packet = V6::icmp(ip, source, message);
    packet.hops = 255;
    frame(STATIONS[port], mac, &packet.octets())
}

/// A router and the hosts around it.
pub struct Links<M> {
    pub machine: M,
    markers: u16,
}

impl<M: Machine> Links<M> {
    pub const fn new(machine: M) -> Self {
        Self {
            machine,
            markers: 0,
        }
    }

    /// The next frame it sends before `until_ms`, answered if it asks for a
    /// host that is there.
    fn next(&mut self, until_ms: u64) -> Option<Sent> {
        let sent = self.machine.next(until_ms)?;
        if let Some(Talk::Asks(ip)) = talk(&sent.frame)
            && is_there(&ip)
        {
            let reply = answer(sent.port, &sent.frame, &ip);
            self.machine.give(sent.port, &reply);
        }
        Some(sent)
    }

    /// What it sends in `ms` milliseconds.
    pub fn run(&mut self, ms: u64) -> Vec<Sent> {
        let until = self.machine.now_ms() + ms;
        std::iter::from_fn(|| self.next(until)).collect()
    }

    /// What it sends until it has dealt with all it was given: until a packet
    /// each way, given after them, has come out twice, and it asked for no host
    /// meanwhile: Linux serves its two links apart, so the first may pass what
    /// waits on the other. `None` when they don't come out.
    pub fn settle(&mut self) -> Option<Vec<Sent>> {
        let mut all = Vec::new();
        let mut quiet = 0;
        loop {
            let mut asked = false;
            for (from, router) in STATIONS.into_iter().enumerate() {
                self.markers = self.markers.wrapping_add(1);
                let (source, to) = (host4(from, 250), host4(1 - from, 250));
                let mut marker = V4::udp(source, to, 0);
                marker.id = self.markers;
                marker.payload = b"a marker".to_vec();
                let mac = station(from, &source);
                self.machine
                    .give(from, &frame(router, mac, &marker.octets()));
                let until = self.machine.now_ms() + 2000;
                loop {
                    let sent = self.next(until)?;
                    if sent.frame.get(34..42) == Some(b"a marker") {
                        if sent.frame[18..20] == self.markers.to_be_bytes() {
                            break;
                        }
                        continue;
                    }
                    asked |= matches!(talk(&sent.frame), Some(Talk::Asks(ip)) if is_there(&ip));
                    all.push(sent);
                }
            }
            quiet = if asked { 0 } else { quiet + 1 };
            if quiet == 2 {
                return Some(all);
            }
        }
    }
}
