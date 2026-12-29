//! The memory of a router whose lookup failed keeps no other neighbour from
//! its lookup. RFC 4861 section 7.2.2 has a node ask for a neighbour once it
//! has a packet for it; Linux frees a `NUD_FAILED` entry whoever it was.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::Address;
use fictionet_net::OwnedNet;
use fictionet_net::address::Ipv6Address;
use fictionet_net::time::Instant;

use super::neighbour_given_up::{ROUTERS, behind, host, send, silent};
use super::no_neighbour_place_free::frames;
use super::support::fixed_pipe::FixedPipe;

/// As many as the Neighbor Cache has places.
const HOSTS: u16 = 8;
/// A lookup begun at 5000 ms has failed, and the failure is remembered.
const FAILED: u64 = 8100;

/// The low octet of each address asked for, and when, from 5000 ms to `end`.
/// `sends` is called before the poll of each millisecond.
fn asked(end: u64, mut sends: impl FnMut(&mut OwnedNet, u64)) -> Vec<(u64, u16)> {
    let (mut port, mut wire) = FixedPipe::pair();
    let mut net = host(&mut port, &mut wire);
    let mut asked = Vec::new();
    for ms in 5000..end {
        sends(&mut net, ms);
        net.poll(Instant::from_millis(ms as i64), &mut port);
        // The target's last octet: Ethernet 14, IPv6 40, ICMPv6 8, then 16.
        asked.extend(frames(&mut wire).iter().map(|f| (ms, u16::from(f[77]))));
    }
    asked
}

fn send_to_silent_hosts(net: &mut OwnedNet) {
    for host in 0..HOSTS {
        let _ = send(net, silent(host));
    }
}

#[test]
fn a_failed_router_gives_its_place_to_another_lookup() {
    for failed in 1..=ROUTERS.len() {
        let asked = asked(FAILED + 1, |net, ms| match ms {
            5000 => ROUTERS[..failed]
                .iter()
                .for_each(|router| drop(send(net, behind(*router)))),
            FAILED => send_to_silent_hosts(net),
            _ => {}
        });
        let mut now: Vec<_> = asked
            .iter()
            .filter(|a| a.0 == FAILED)
            .map(|a| a.1)
            .collect();
        now.sort_unstable();
        let hosts: Vec<_> = (100..100 + HOSTS).collect();
        assert_eq!(now, hosts, "with {failed} failed routers");
    }
}

/// The next packet through the router asks for it again, once each
/// RetransTimer (1000 ms), however many packets there are.
#[test]
fn a_router_whose_memory_was_taken_is_asked_for_by_the_next_packet() {
    let router = ROUTERS[0];
    let asked = asked(11_000, |net, ms| match ms {
        5000 | 8200 | 8300 => drop(send(net, behind(router))),
        FAILED => send_to_silent_hosts(net),
        _ => {}
    });
    let times: Vec<_> = asked
        .iter()
        .filter(|a| a.1 == router)
        .map(|a| a.0)
        .collect();
    assert_eq!(times, [5000, 6000, 7000, 8200, 9200, 10_200]);
}

/// The choice among default routers passes over the one that failed, whether
/// or not its memory was taken (RFC 4861 section 6.3.6).
#[test]
fn the_choice_among_routers_does_not_depend_on_the_memory() {
    /// A host that only a default router leads to.
    const fn far(host: u16) -> Address {
        Address::V6(Ipv6Address::new(0x2001, 0xdb8, 0xff, 0, 0, 0, 0, host).octets())
    }
    for taken in [false, true] {
        let asked = asked(11_400, |net, ms| match ms {
            5000 => drop(send(net, far(1))),
            FAILED if taken => send_to_silent_hosts(net),
            8200 => drop(send(net, far(2))),
            11_300 => drop(send(net, far(3))),
            _ => {}
        });
        let routers: Vec<_> = asked
            .into_iter()
            .filter(|a| ROUTERS.contains(&a.1))
            .collect();
        let [first, second] = ROUTERS;
        let expected = [
            (5000, first),
            (6000, first),
            (7000, first),
            (8200, second),
            (9200, second),
            (10_200, second),
            (11_300, first),
        ];
        assert_eq!(routers, expected, "memory taken: {taken}");
    }
}
