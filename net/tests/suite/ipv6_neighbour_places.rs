//! Datagrams to as many IPv6 neighbours as the Neighbor Cache has places.

use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint};
use fictionet_net::{Limits, Net, OwnedNet, UdpSocket};

use super::no_neighbour_place_free::{frames, put};
use super::support::fixed_pipe::FixedPipe;
use super::v6::eth_icmpv6;

const PREFIX: u128 = 0xfd00 << 112;
const OUR_MAC: [u8; 6] = [2, 0, 0, 0, 0, 1];

const fn address(host: u8) -> u128 {
    PREFIX | host as u128
}

const fn mac(host: u8) -> [u8; 6] {
    [2, 0, 0, 0, 1, host]
}

/// What the host sent to its neighbours.
#[derive(Debug, PartialEq, Eq)]
enum Sent {
    /// A lookup: a solicitation to the group of the host's address.
    Lookup(u8),
    /// A probe: a solicitation to the host itself.
    Probe(u8),
    /// A datagram.
    Datagram(u8),
}

fn read(frame: &[u8]) -> Option<Sent> {
    let to = u128::from_be_bytes(frame[38..54].try_into().unwrap());
    match (frame[20], frame[54]) {
        (17, _) => Some(Sent::Datagram(to as u8)),
        (58, 135) => {
            let target = u128::from_be_bytes(frame[62..78].try_into().unwrap());
            if target == address(1) {
                None
            } else if to == target {
                Some(Sent::Probe(target as u8))
            } else {
                Some(Sent::Lookup(target as u8))
            }
        }
        _ => None,
    }
}

/// Our host and the wire its neighbours are on.
struct Link {
    net: OwnedNet,
    port: FixedPipe,
    wire: FixedPipe,
    /// One socket for each neighbour, so none waits for another.
    sockets: Vec<UdpSocket>,
    now: i64,
}

impl Link {
    /// Our host, its address tested, at 5 s.
    fn new() -> Self {
        let (mut port, wire) = FixedPipe::pair();
        let hardware = HardwareAddress::Ethernet(EthernetAddress(OUR_MAC));
        let mut net = Net::builder(super::net_config_of(hardware, 1, 1))
            .limits(Limits::new().udp(16, 4, 2048))
            .build(&mut port, Instant::ZERO)
            .unwrap();
        net.set_ip_addrs(&[IpCidr::new(
            IpAddress::from(core::net::Ipv6Addr::from(address(1))),
            64,
        )
        .unwrap()])
            .unwrap();
        let sockets = (0..16).map(|n| net.bind_udp(4000 + n).unwrap()).collect();
        let mut link = Self {
            net,
            port,
            wire,
            sockets,
            now: 0,
        };
        for ms in (0..=5000).step_by(10) {
            link.poll(ms);
        }
        link
    }

    /// Polls at `ms` and answers what went to the neighbours.
    fn poll(&mut self, ms: i64) -> Vec<Sent> {
        self.now = ms;
        self.net.poll(Instant::from_millis(ms), &mut self.port);
        frames(&mut self.wire)
            .iter()
            .filter_map(|frame| read(frame))
            .collect()
    }

    /// Sends a datagram to `host` and polls.
    fn send(&mut self, host: u8) -> Vec<Sent> {
        let to = IpEndpoint::new(
            IpAddress::from(core::net::Ipv6Addr::from(address(host))),
            9000,
        );
        self.net
            .udp_mut(&self.sockets[usize::from(host % 16)])
            .send_to(b"hello", to)
            .unwrap();
        self.poll(self.now)
    }

    /// `host` answers a solicitation: it is confirmed reachable.
    fn answer(&mut self, host: u8) -> Vec<Sent> {
        let mut message = vec![136, 0, 0, 0, 0x60, 0, 0, 0];
        message.extend(address(host).to_be_bytes());
        message.extend([2, 1]);
        message.extend(mac(host));
        let frame = eth_icmpv6(OUR_MAC, mac(host), address(host), address(1), message);
        put(&mut self.wire, &frame);
        self.poll(self.now)
    }

    /// Looks `host` up at `ms`, a datagram for it waiting.
    fn meet(&mut self, ms: i64, host: u8) {
        self.poll(ms);
        assert_eq!(self.send(host), [Sent::Lookup(host)], "at {ms}");
        assert_eq!(self.answer(host), [Sent::Datagram(host)], "at {ms}");
    }

    /// Meets the hosts of `order`, 100 ms apart, from 5 s on.
    fn meet_all(&mut self, order: &[u8]) {
        for (n, host) in order.iter().enumerate() {
            self.meet(5000 + 100 * n as i64, *host);
        }
    }

    /// Lets the time `ReachableTime` can have at most pass: every neighbour
    /// is STALE.
    fn age(&mut self) {
        for ms in (6000..=60_000).step_by(100) {
            assert_eq!(self.poll(ms), [], "at {ms}");
        }
    }
}

/// RFC 4861 section 7.3.3: "The first time a node sends a packet to a
/// neighbor whose entry is STALE, the sender changes the state to DELAY".
/// The packet goes, whatever the states of the other neighbours are.
#[test]
fn a_stale_neighbour_is_sent_to_while_all_others_are_in_delay() {
    let mut link = Link::new();
    link.meet_all(&[11, 12, 13, 14, 15, 16, 17, 18]);
    link.age();
    for host in [11, 12, 13, 14, 15, 16, 17, 18] {
        assert_eq!(link.send(host), [Sent::Datagram(host)]);
    }
}

/// While all eight places are in use the lookup of a ninth neighbour waits.
/// It is made, and its datagram goes, whether the eight answer the probes
/// they get after the delay (RFC 4861 section 7.3.3) or not.
#[test]
fn a_ninth_neighbour_is_looked_up_in_the_end() {
    for answering in [true, false] {
        let mut link = Link::new();
        link.meet_all(&[11, 12, 13, 14, 15, 16, 17, 18]);
        link.age();
        for host in [11, 12, 13, 14, 15, 16, 17, 18] {
            assert_eq!(link.send(host), [Sent::Datagram(host)]);
        }
        assert_eq!(link.send(19), [], "no place is free");

        let mut went = false;
        for ms in (link.now..=link.now + 60_000).step_by(10) {
            let mut sent = link.poll(ms);
            while let Some(frame) = sent.pop() {
                match frame {
                    Sent::Probe(host) if answering => sent.extend(link.answer(host)),
                    Sent::Lookup(19) => sent.extend(link.answer(19)),
                    Sent::Datagram(19) => went = true,
                    _ => {}
                }
            }
        }
        assert!(went, "answering: {answering}");
    }
}

/// Seven silent hosts are looked up, and a router of the Default Router List
/// has the eighth place. An Echo Reply to a ninth neighbour waits: its first
/// solicitation goes when the seven had their three solicitations (RFC 4861
/// section 7.2.2) and their places are free. `poll_at` names each of the
/// times until then.
#[test]
fn an_echo_reply_to_a_ninth_neighbour_waits_for_a_place() {
    let mut link = Link::new();
    let router = (0xfe80 << 112) | 0xfe;
    let all_nodes = (0xff02 << 112) | 1;
    // Router Lifetime 1800 s and a Source Link-Layer Address option.
    let mut advertisement = vec![134, 0, 0, 0, 64, 0, 7, 8, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1];
    advertisement.extend(mac(0xfe));
    let group = [0x33, 0x33, 0, 0, 0, 1];
    let frame = eth_icmpv6(group, mac(0xfe), router, all_nodes, advertisement);
    put(&mut link.wire, &frame);
    link.poll(5000);
    for host in 11..=17 {
        assert_eq!(link.send(host), [Sent::Lookup(host)]);
    }
    let far = IpAddress::v6(0x2001, 0xdb8, 0, 0, 0, 0, 0, 99);
    link.net
        .udp_mut(&link.sockets[2])
        .send_to(b"hello", IpEndpoint::new(far, 9000))
        .unwrap();
    assert_eq!(link.poll(5000), [Sent::Datagram(99)], "the router is known");

    let echo = vec![128, 0, 0, 0, 0, 1, 0, 1];
    let frame = eth_icmpv6(OUR_MAC, mac(19), address(19), address(1), echo);
    put(&mut link.wire, &frame);
    for ms in [5000, 6000, 7000] {
        assert!(!link.poll(ms).contains(&Sent::Lookup(19)), "at {ms}");
        let next = link.net.poll_at(Instant::from_millis(ms));
        assert_eq!(next, Some(Instant::from_millis(ms + 1000)), "at {ms}");
    }
    assert_eq!(link.poll(8000), [Sent::Lookup(19)]);
}

/// Seven neighbours are in DELAY and one place is empty. The new neighbour
/// takes that one (RFC 4861 section 7.2.2), so each of the seven keeps its
/// own.
#[test]
fn a_new_neighbour_is_looked_up_in_the_last_empty_place() {
    let known = [11, 12, 13, 14, 15, 16, 17];
    let mut link = Link::new();
    link.meet_all(&known);
    link.age();
    for host in known {
        assert_eq!(link.send(host), [Sent::Datagram(host)]);
    }
    link.meet(61_000, 26);
    for host in known {
        assert_eq!(link.send(host), [Sent::Datagram(host)]);
    }
}

/// Eight silent hosts are looked up at once, one in each place.
#[test]
fn every_place_takes_a_lookup() {
    let mut link = Link::new();
    for host in 11..=18 {
        assert_eq!(link.send(host), [Sent::Lookup(host)]);
    }
}
