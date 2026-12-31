//! Datagrams to as many IPv6 neighbours as the Neighbor Cache has places.

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_layer_link::nd::ROUTERS6;
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv6Address};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet, UdpMetadata, UdpSocket};
use fictionet_net::{PollIngressSingleResult, PollResult};

use super::no_neighbour_place_free::{frames, put};
use super::support::fixed_pipe::FixedPipe;
use super::v6::eth_icmpv6;

const UDP: UdpBuffers = UdpBuffers::new().datagrams(128).bytes(8192);

const PREFIX: u128 = 0xfd00 << 112;
const OUR_MAC: [u8; 6] = [2, 0, 0, 0, 0, 1];

const fn address(host: u8) -> u128 {
    PREFIX | host as u128
}

const fn mac(host: u8) -> [u8; 6] {
    [2, 0, 0, 0, 1, host]
}

/// What the host sent to its neighbours.
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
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
        Self::with_places(8)
    }

    /// The same with `places` places for neighbours.
    fn with_places(places: usize) -> Self {
        let (mut port, wire) = FixedPipe::pair();
        let hardware = HardwareAddress::Ethernet(EthernetAddress(OUR_MAC));
        let mut net = Net::builder(hardware, super::secrets_of(1, 1))
            .neighbors(places)
            .udp_capacity(16)
            .build(&mut port, Instant::ZERO)
            .unwrap();
        net.set_ip_addrs(&[
            Cidr::new(Address::from(core::net::Ipv6Addr::from(address(1))), 64).unwrap(),
        ])
        .unwrap();
        let sockets = (0..16)
            .map(|n| net.bind_udp(4000 + n, UDP, UdpOptions::new()).unwrap())
            .collect();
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
        self.queue(host);
        self.poll(self.now)
    }

    /// Hands the host a datagram to `host`.
    fn queue(&mut self, host: u8) {
        let to = Endpoint::new(
            Address::from(core::net::Ipv6Addr::from(address(host))),
            9000,
        );
        self.net
            .udp_mut(&self.sockets[usize::from(host % 16)])
            .send_to(b"hello", to)
            .unwrap();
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

    /// `host` has no place, and each of `others` has one: a datagram to it
    /// goes at once. `host` is asked for last, since that takes a place.
    fn gave_up(&mut self, host: u8, others: &[u8]) {
        for other in others {
            assert_eq!(self.send(*other), [Sent::Datagram(*other)]);
        }
        self.poll(self.now + 1000);
        assert_eq!(self.send(host), [Sent::Lookup(host)]);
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

/// RFC 4861 section 7.3.3: the entry stays in DELAY for
/// `DELAY_FIRST_PROBE_TIME`, five seconds, and with no confirmation by then
/// "the sender changes the state to PROBE and sends a Neighbor
/// Solicitation". `poll_at` names that time once the datagram went, and
/// the probe goes at it.
#[test]
fn a_stale_neighbour_sent_to_is_probed_five_seconds_later() {
    let mut link = Link::new();
    link.meet_all(&[11]);
    link.age();
    assert_eq!(link.send(11), [Sent::Datagram(11)]);
    let probe = link.now + 5000;
    assert_eq!(
        link.net.poll_at(Instant::from_millis(link.now)),
        Some(Instant::from_millis(probe))
    );
    assert_eq!(link.poll(probe - 1), []);
    assert_eq!(link.poll(probe), [Sent::Probe(11)]);
}

/// Eight lookups are under way, and the lookup of a ninth neighbour waits. It
/// is made, and its datagram goes, whether the eight answer or not.
#[test]
fn a_ninth_neighbour_is_looked_up_in_the_end() {
    for answering in [true, false] {
        let mut link = Link::new();
        for host in 11..=18 {
            assert_eq!(link.send(host), [Sent::Lookup(host)]);
        }
        assert_eq!(link.send(19), [], "no place is free");

        let mut went = false;
        for ms in (link.now..=link.now + 60_000).step_by(10) {
            let mut sent = link.poll(ms);
            while let Some(frame) = sent.pop() {
                match frame {
                    Sent::Lookup(19) => sent.extend(link.answer(19)),
                    Sent::Lookup(host) if answering => sent.extend(link.answer(host)),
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
    let far = Address::from(Ipv6Address::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 99));
    link.net
        .udp_mut(&link.sockets[2])
        .send_to(b"hello", Endpoint::new(far, 9000))
        .unwrap();
    assert_eq!(link.poll(5000), [Sent::Datagram(99)], "the router is known");

    let echo = vec![128, 0, 0, 0, 0, 1, 0, 1];
    let frame = eth_icmpv6(OUR_MAC, mac(19), address(19), address(1), echo);
    put(&mut link.wire, &frame);
    for ms in [5000, 6000, 7000] {
        assert!(!link.poll(ms).contains(&Sent::Lookup(19)), "at {ms}");
        let next = link.net.poll_at(Instant::from_millis(ms));
        assert_eq!(next, Some(Instant::from_millis(ms + 1000)), "at {ms}");

        let now = Instant::from_micros(ms * 1000 + 237);
        let wake = link.net.poll_at(now);
        assert!(
            wake.is_some_and(|at| at < Instant::from_millis(ms + 1001)),
            "{now:?}: {wake:?}"
        );

        let before = Instant::from_micros((ms + 1000) * 1000 - 1);
        link.net.poll(before, &mut link.port);
        assert!(
            !frames(&mut link.wire)
                .iter()
                .any(|f| read(f) == Some(Sent::Lookup(19)))
        );
    }
    assert_eq!(link.poll(8000), [Sent::Lookup(19)]);
}

/// A reply waiting for a neighbour is dropped when it loses its source.
#[test]
fn replacing_the_only_address_drops_the_waiting_echo_reply() {
    let mut link = Link::new();
    for host in 11..=18 {
        assert_eq!(link.send(host), [Sent::Lookup(host)]);
    }
    let echo = vec![128, 0, 0, 0, 0, 1, 0, 1];
    let request = eth_icmpv6(OUR_MAC, mac(19), address(19), address(1), echo);
    put(&mut link.wire, &request);
    assert_eq!(link.poll(5000), []);

    assert_eq!(link.poll(5900), []);
    link.net
        .set_ip_addrs(&[
            Cidr::new(Address::from(core::net::Ipv6Addr::from(address(2))), 64).unwrap(),
        ])
        .unwrap();
    let _ = link
        .net
        .poll_ingress_single(Instant::from_millis(6000), &mut super::NoFrames);
    assert_eq!(link.poll(6001), [Sent::Lookup(2)]);
    assert_eq!(
        link.net.poll_at(Instant::from_millis(6001)),
        Some(Instant::from_millis(7001))
    );
    for ms in [7000, 7001, 8001, 9001] {
        assert!(!link.poll(ms).contains(&Sent::Lookup(19)), "at {ms}");
    }

    // There is room and a new request to the new address starts a lookup.
    let echo = vec![128, 0, 0, 0, 0, 2, 0, 1];
    let request = eth_icmpv6(OUR_MAC, mac(19), address(19), address(2), echo);
    put(&mut link.wire, &request);
    assert_eq!(link.poll(9001), [Sent::Lookup(19)]);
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

/// Every neighbour is REACHABLE.
#[test]
fn a_new_neighbour_is_looked_up_while_all_places_are_reachable() {
    let mut link = Link::new();
    link.meet_all(&[11, 12, 13, 14, 15, 16, 17, 18]);
    link.meet(7000, 26);
}

/// Of REACHABLE neighbours the one confirmed longest ago goes, whatever its
/// place.
#[test]
fn a_new_neighbour_takes_the_place_of_the_reachable_one_confirmed_longest_ago() {
    let mut link = Link::new();
    link.meet_all(&[11, 12, 13, 14, 15, 16, 17, 18]);
    link.meet(7000, 19);
    link.meet(9000, 20);
    link.gave_up(12, &[13, 14, 15, 16, 17, 18, 19, 20]);
}

/// A STALE neighbour goes before a REACHABLE one.
#[test]
fn a_new_neighbour_takes_a_stale_place_before_a_reachable_one() {
    let mut link = Link::new();
    link.meet_all(&[11, 12, 13, 14, 15, 16, 17, 18]);
    link.age();
    // Seven are confirmed again, by the probe of the DELAY a send starts.
    for host in [11, 12, 13, 15, 16, 17, 18] {
        assert_eq!(link.send(host), [Sent::Datagram(host)]);
    }
    let mut probed = link.poll(65_000);
    probed.sort_by_key(|sent| match sent {
        Sent::Lookup(host) | Sent::Probe(host) | Sent::Datagram(host) => *host,
    });
    assert_eq!(probed, [11, 12, 13, 15, 16, 17, 18].map(Sent::Probe));
    for host in [11, 12, 13, 15, 16, 17, 18] {
        link.answer(host);
    }
    link.meet(65_100, 26);
    link.gave_up(14, &[11, 12, 13, 15, 16, 17, 18, 26]);
}

/// Every neighbour is in DELAY. The one confirmed longest ago goes, not the
/// one a datagram was sent to first.
#[test]
fn a_new_neighbour_is_looked_up_while_all_places_are_in_delay() {
    let mut link = Link::new();
    link.meet_all(&[14, 11, 12, 13, 15, 16, 17, 18]);
    link.age();
    for host in [18, 17, 16, 15, 14, 13, 12, 11] {
        assert_eq!(link.send(host), [Sent::Datagram(host)]);
        link.poll(link.now + 10);
    }
    link.meet(61_000, 26);
    link.gave_up(14, &[11, 12, 13, 15, 16, 17, 18, 26]);
}

/// Every neighbour is in PROBE.
#[test]
fn a_new_neighbour_is_looked_up_while_all_places_are_in_probe() {
    let mut link = Link::new();
    link.meet_all(&[14, 11, 12, 13, 15, 16, 17, 18]);
    link.age();
    for host in [18, 17, 16, 15, 14, 13, 12, 11] {
        assert_eq!(link.send(host), [Sent::Datagram(host)]);
    }
    let probed = link.poll(65_000);
    assert_eq!(probed.len(), 8, "{probed:?}");
    assert!(probed.iter().all(|sent| matches!(sent, Sent::Probe(_))));
    assert_eq!(link.send(26), [Sent::Lookup(26)]);
}

/// A lookup under way keeps its place while another neighbour can go.
#[test]
fn a_new_neighbour_does_not_end_the_lookup_of_another() {
    let mut link = Link::new();
    link.meet_all(&[11, 12, 13, 14, 15, 16, 17]);
    link.poll(7000);
    assert_eq!(link.send(18), [Sent::Lookup(18)]);
    link.meet(7100, 26);
    assert_eq!(link.answer(18), [Sent::Datagram(18)]);
    link.gave_up(11, &[12, 13, 14, 15, 16, 17, 18, 26]);
}

/// Seven REACHABLE neighbours and two new ones, sent to in turn: neither
/// lookup takes the place of the other, so both are found when they answer.
#[test]
fn two_new_neighbours_at_one_time_are_both_found() {
    let mut link = Link::new();
    link.meet_all(&[11, 12, 13, 14, 15, 16, 17]);
    let (mut found, mut answers) = (Vec::new(), Vec::new());
    for ms in (6000..=6100).step_by(10) {
        let mut sent = link.poll(ms);
        if ms % 100 == 0 {
            for host in [20, 21] {
                sent.extend(link.send(host));
            }
        }
        // A lookup is answered 50 ms later.
        answers.retain(|(at, host)| {
            let due = *at == ms;
            if due {
                sent.extend(link.answer(*host));
            }
            !due
        });
        for one in sent {
            match one {
                Sent::Lookup(host) | Sent::Probe(host) => answers.push((ms + 50, host)),
                Sent::Datagram(host) if !found.contains(&host) => found.push(host),
                Sent::Datagram(_) => {}
            }
        }
    }
    found.sort_unstable();
    assert_eq!(found, [20, 21]);
}

/// Eight lookups are under way. The ninth neighbour ends none of them (RFC
/// 4861 section 7.2.2): it waits until one of the eight answers, and takes that
/// place. It is asked for at once: section 7.3.3 spaces the solicitations "on a
/// per-neighbor basis".
#[test]
fn a_ninth_lookup_waits_for_the_first_answer() {
    let mut link = Link::new();
    for host in 11..=18 {
        assert_eq!(link.send(host), [Sent::Lookup(host)]);
    }
    assert_eq!(link.send(19), []);
    assert_eq!(link.answer(11), [Sent::Datagram(11), Sent::Lookup(19)]);
    for host in 12..=19 {
        assert_eq!(link.answer(host), [Sent::Datagram(host)]);
    }
}

/// RFC 4861 section 7.2.2: "Once address resolution completes, the node
/// transmits any queued packets." The ninth neighbour is served before the two
/// that answer, and takes a place only once their datagrams have gone.
#[test]
fn an_answered_neighbour_has_its_datagram_before_another_takes_its_place() {
    let mut link = Link::new();
    (11..=18).for_each(|host| link.queue(host));
    let mut asked = link.poll(5000);
    asked.sort_unstable();
    assert_eq!(asked, (11..=18).map(Sent::Lookup).collect::<Vec<_>>());
    link.queue(19);
    assert_eq!(link.poll(5100), []);
    link.now = 5200;
    assert_eq!(link.answer(11), [Sent::Datagram(11), Sent::Lookup(19)]);
    link.now = 5400;
    assert_eq!(link.answer(12), [Sent::Datagram(12)]);
}

/// A datagram that lost its source is between two that can go, and an echo
/// reply waits for a new neighbour. The one that can go to the neighbour whose
/// place is wanted goes before the place does (RFC 4861 section 7.2.2).
#[test]
fn a_datagram_behind_one_that_lost_its_source_goes_before_its_neighbour_does() {
    let mut link = Link::new();
    let cidr =
        |host| Cidr::new(Address::from(core::net::Ipv6Addr::from(address(host))), 64).unwrap();
    link.net.set_ip_addrs(&[cidr(1), cidr(2)]).unwrap();
    for ms in (5000..=7000).step_by(10) {
        link.poll(ms);
    }
    for (n, host) in [14, 11, 12, 13, 15, 16, 17, 18].into_iter().enumerate() {
        link.meet(7000 + 100 * n as i64, host);
    }
    link.queue(12);
    let lost = UdpMetadata::new(
        Endpoint::new(cidr(13).address(), 9000),
        Some(cidr(2).address()),
    );
    link.net
        .udp_mut(&link.sockets[13])
        .send_to(b"hello", lost)
        .unwrap();
    link.queue(14);
    link.net.set_ip_addrs(&[cidr(1)]).unwrap();
    let echo = vec![128, 0, 0, 0, 0, 1, 0, 1];
    let frame = eth_icmpv6(OUR_MAC, mac(19), address(19), address(1), echo);
    put(&mut link.wire, &frame);
    assert_eq!(
        link.poll(8000),
        [Sent::Datagram(12), Sent::Datagram(14), Sent::Lookup(19)]
    );
}

/// Nine new neighbours want a place in one poll, and seven known ones have a
/// datagram waiting. The datagrams go first, then as many lookups as there are
/// places, and the poll ends. One at the same time sends nothing more.
#[test]
fn nine_lookups_take_the_eight_places_of_known_neighbours_in_one_poll() {
    let mut link = Link::new();
    link.meet_all(&[11, 12, 13, 14, 15, 16, 17, 18]);
    (12..=27).for_each(|host| link.queue(host));
    let sent = link.poll(6000);
    let (datagrams, lookups) = sent.split_at(7);
    assert!(
        datagrams
            .iter()
            .all(|s| matches!(s, Sent::Datagram(12..=18)))
    );
    assert_eq!(lookups.len(), 8);
    assert!(lookups.iter().all(|s| matches!(s, Sent::Lookup(19..=27))));
    assert_eq!(link.poll(6000), []);
}

/// An echo reply alone waits for a neighbour, and no socket has anything to
/// send. The poll that puts the lookup off sends it too; the polls after it say
/// that no socket changed.
#[test]
fn a_lookup_put_off_for_an_echo_reply_is_no_change_of_a_socket() {
    let mut link = Link::new();
    link.meet_all(&[11, 12, 13, 14, 15, 16, 17, 18]);
    let now = Instant::from_millis(6000);
    link.net.poll(now, &mut link.port);
    let echo = vec![128, 0, 0, 0, 0, 1, 0, 1];
    let frame = eth_icmpv6(OUR_MAC, mac(19), address(19), address(1), echo);
    put(&mut link.wire, &frame);
    assert_eq!(
        link.net.poll_ingress_single(now, &mut link.port),
        PollIngressSingleResult::PacketProcessed
    );
    link.net.poll_egress(now, &mut link.port);
    let sent = frames(&mut link.wire);
    assert_eq!(
        sent.iter().filter_map(|f| read(f)).collect::<Vec<_>>(),
        [Sent::Lookup(19)]
    );
    assert_eq!(link.net.poll_egress(now, &mut link.port), PollResult::None);
    assert_eq!(link.net.poll(now, &mut link.port), PollResult::None);
    assert_eq!(
        link.net.poll_ingress_single(now, &mut link.port),
        PollIngressSingleResult::None
    );
}

/// An echo reply waits for a new neighbour, and more datagrams for the host
/// itself wait than one poll delivers. They cross no link, so they do not hold
/// up the lookup.
#[test]
fn datagrams_inside_the_host_do_not_hold_up_a_lookup_put_off() {
    let mut link = Link::new();
    link.meet_all(&[11, 12, 13, 14, 15, 16, 17, 18]);
    (0..100).for_each(|_| link.queue(1));
    let echo = vec![128, 0, 0, 0, 0, 1, 0, 1];
    let frame = eth_icmpv6(OUR_MAC, mac(19), address(19), address(1), echo);
    put(&mut link.wire, &frame);
    assert_eq!(link.poll(6000), [Sent::Lookup(19)]);
}

/// RFC 4861 section 7.3.3: "Neighbor Solicitations are rate-limited on a
/// per-neighbor basis". The new one was never asked for, so it waits for no
/// other, also when it takes the place of one asked for a moment ago.
#[test]
fn a_new_neighbour_is_looked_up_at_once_after_eight_others() {
    let mut link = Link::new();
    link.meet_all(&[11, 12, 13, 14, 15, 16, 17, 18]);
    link.poll(5710);
    assert_eq!(link.send(26), [Sent::Lookup(26)]);
}

/// The one that lost its place was asked for at 5000 ms: "A node MUST NOT
/// send Neighbor Solicitations to the same neighbor more frequently than once
/// every `RetransTimer` milliseconds" (RFC 4861 section 7.3.3).
#[test]
fn a_neighbour_that_lost_its_place_is_not_asked_again_within_a_second() {
    let mut link = Link::new();
    link.meet_all(&[11, 12, 13, 14, 15, 16, 17, 18]);
    link.meet(5710, 26);
    link.poll(5720);
    assert_eq!(link.send(11), []);
    assert_eq!(link.poll(5999), []);
    assert_eq!(link.poll(6000), [Sent::Lookup(11)]);
}

/// The same for one that got a place again and lost it again, without being
/// asked for in between.
#[test]
fn a_neighbour_that_lost_its_place_twice_is_not_asked_again_within_a_second() {
    let mut link = Link::new();
    link.meet_all(&[11, 12, 13, 14, 15, 16, 17, 18]);
    link.meet(5710, 26);
    link.poll(5720);
    assert_eq!(link.send(11), []);
    // Its second answer comes, and the others are confirmed after it.
    assert_eq!(link.answer(11), [Sent::Datagram(11)]);
    link.poll(5730);
    for other in [13, 14, 15, 16, 17, 18, 26] {
        assert_eq!(link.answer(other), []);
    }
    link.meet(5740, 28);
    link.poll(5750);
    assert_eq!(link.send(11), []);
    assert_eq!(link.poll(5999), []);
    assert_eq!(link.poll(6000), [Sent::Lookup(11)]);
}

/// Sixteen are asked for from 5000 to 5300 ms. Then twenty others get a place
/// and lose it, and none of them is asked for: they answer unasked. The cache
/// knows the times of eight that lost their place, so a new one waits as if it
/// were the ninth, asked for at 5140 ms, and not longer.
#[test]
fn a_new_neighbour_waits_for_no_time_at_which_none_was_asked_for() {
    let mut link = Link::new();
    for host in 0..16 {
        link.meet(5000 + 20 * i64::from(host), 11 + host);
    }
    for host in 0..20 {
        link.poll(5310 + 10 * i64::from(host));
        assert_eq!(link.send(27 + host), []);
        assert_eq!(link.answer(27 + host), [Sent::Datagram(27 + host)]);
    }
    link.poll(5510);
    assert_eq!(link.send(47), []);
    assert_eq!(link.poll(6139), []);
    assert_eq!(link.poll(6140), [Sent::Lookup(47)]);
}

/// Withdraws our address at `gone` and sets it again at `back`, polling every
/// 10 ms until it is assigned, and answers what was looked up in between.
fn readdress(link: &mut Link, gone: i64, back: i64) -> Vec<Sent> {
    let ours = Cidr::new(Address::from(core::net::Ipv6Addr::from(address(1))), 64).unwrap();
    let mut went = vec![];
    for ms in (gone..back).step_by(10) {
        link.poll(ms - 10);
        if ms == gone {
            link.net.set_ip_addrs(&[]).unwrap();
        }
        went.extend(link.poll(ms));
    }
    link.net.set_ip_addrs(&[ours]).unwrap();
    // The test of the address takes `RetransTimer` (RFC 4862 section 5.4).
    for ms in (back..back + 1000).step_by(10) {
        went.extend(link.poll(ms));
    }
    went
}

/// Polls every 10 ms for five seconds and answers when `host` was looked up.
fn lookups(link: &mut Link, host: u8) -> Vec<i64> {
    let mut at = vec![];
    for ms in (link.now..link.now + 5000).step_by(10) {
        if link.poll(ms).contains(&Sent::Lookup(host)) {
            at.push(ms);
        }
    }
    at
}

/// RFC 4861 section 7.2.2: "If no Neighbor Advertisement is received after
/// `MAX_MULTICAST_SOLICIT` solicitations, address resolution has failed." Our
/// address is withdrawn after the first and set again before the second is
/// due. The second goes as soon as the address is assigned, the third
/// `RetransTimer` later: one that could not go is not counted.
#[test]
fn a_lookup_sends_its_three_solicitations_though_the_address_went_away() {
    for back in [5740, 5900, 6500] {
        let mut link = Link::new();
        link.poll(5720);
        assert_eq!(link.send(11), [Sent::Lookup(11)]);
        assert_eq!(readdress(&mut link, 5730, back), []);
        assert_eq!(lookups(&mut link, 11), [back + 1000, back + 2000]);
    }
}

/// The address is gone when the second is due, so the lookup ends. It is not
/// remembered as failed: a packet starts a new one, with three solicitations.
#[test]
fn a_lookup_that_ended_for_want_of_an_address_is_begun_again() {
    let mut link = Link::new();
    link.poll(5720);
    assert_eq!(link.send(11), [Sent::Lookup(11)]);
    assert_eq!(readdress(&mut link, 5730, 6800), []);
    link.poll(7800);
    assert_eq!(link.send(11), [Sent::Lookup(11)]);
    link.now += 10;
    assert_eq!(lookups(&mut link, 11), [8800, 9800]);
}

/// The last address is gone for good. The lookup ends, and after that the host
/// has nothing to wake for.
#[test]
fn a_lookup_ends_when_the_last_address_is_gone() {
    let mut link = Link::new();
    link.poll(5720);
    assert_eq!(link.send(11), [Sent::Lookup(11)]);
    link.poll(5730);
    link.net.set_ip_addrs(&[]).unwrap();
    assert_eq!(link.poll(5730), []);
    let mut woken = vec![];
    while let Some(at) = link.net.poll_at(Instant::from_millis(link.now)) {
        let at = at.total_millis();
        assert!(at > link.now, "at {} poll_at names {at}", link.now);
        woken.push(at);
        assert!(woken.len() < 50, "{woken:?}");
        assert_eq!(link.poll(at), []);
    }
    assert_eq!(woken[0], 6720, "the second solicitation is due");
}

/// Two routers advertise themselves and keep their places (RFC 4861 section
/// 6.3.4). The one place left finds each host on the link in turn.
#[test]
fn the_fewest_places_find_a_host_beside_two_routers() {
    let mut link = Link::with_places(ROUTERS6 + 1);
    for router in [0xfd, 0xfe] {
        let from = (0xfe80 << 112) | u128::from(router);
        // Router Lifetime 1800 s and a Source Link-Layer Address option.
        let mut advertisement = vec![134, 0, 0, 0, 64, 0, 7, 8, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1];
        advertisement.extend(mac(router));
        let group = [0x33, 0x33, 0, 0, 0, 1];
        let all_nodes = (0xff02 << 112) | 1;
        let frame = eth_icmpv6(group, mac(router), from, all_nodes, advertisement);
        put(&mut link.wire, &frame);
        link.poll(5000);
    }
    link.meet(5100, 11);
    link.meet(7000, 12);
}
