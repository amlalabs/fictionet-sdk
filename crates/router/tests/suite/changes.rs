//! Routes, addresses, ports and the rule change while packets wait.

use super::ethernet::{HOST, settled, tells_its_address};
use super::*;

/// A router whose packet for `to` waits for the hardware address of its next
/// hop on port 1.
fn waiting(routes: Vec<(usize, Route)>, to: [u8; 4]) -> (Rig, u64, Vec<u8>) {
    let mut r = rig(&[IP, ETHERNET, IP], routes);
    let now = settled(&mut r);
    let p = packet4(A, to, 100, 0, 64);
    let asked = r.give(now, 0, &p);
    assert!(matches!(&asked[..], [(1, question)] if question[12..14] == [8, 6]));
    (r, now, p)
}

const FAR: [u8; 4] = [192, 0, 2, 1];

fn far(port: usize) -> (usize, Route) {
    route(port, cidr(v4(FAR), 32), v4([10, 0, port as u8, 9]))
}

#[test]
fn a_waiting_packet_is_dropped_when_the_new_routes_lead_elsewhere() {
    let (mut r, now, p) = waiting(vec![far(1)], FAR);
    r.router.set_routes(vec![far(2)]).unwrap();
    assert_eq!(r.give(now, 1, &tells_its_address(1)), []);
    assert_eq!(r.router.counts(0).unwrap().changed, 1);
    assert_eq!(r.give(now, 0, &p), [(2, one_hop_on(&p))]);
}

#[test]
fn a_waiting_packet_goes_when_the_new_routes_lead_the_same_way() {
    let (mut r, now, p) = waiting(vec![far(1)], FAR);
    let wider = route(1, cidr(v4([0; 4]), 0), v4([10, 0, 1, 9]));
    r.router.set_routes(vec![wider]).unwrap();
    let sent = r.give(now, 1, &tells_its_address(1));
    assert!(matches!(&sent[..], [(1, f)] if f[14..] == one_hop_on(&p)));
}

#[test]
fn a_waiting_packet_without_a_way_any_more_is_dropped() {
    let (mut r, now, _) = waiting(vec![far(1)], FAR);
    r.router.set_routes(vec![]).unwrap();
    assert_eq!(r.give(now, 1, &tells_its_address(1)), []);
    assert_eq!(r.router.counts(0).unwrap().changed, 1);
}

#[test]
fn a_waiting_packet_goes_no_more_by_an_expired_route() {
    let mut soon = far(1);
    soon.1.expires_at = Some(at_ms(5_100));
    let (mut r, now, p) = waiting(
        vec![soon, route(2, cidr(v4([0; 4]), 0), v4([10, 0, 2, 9]))],
        FAR,
    );
    assert!(now <= 5_100);
    assert_eq!(r.poll(5_101), []);
    assert_eq!(r.router.counts(0).unwrap().changed, 1);
    assert_eq!(r.give(5_101, 0, &p), [(2, one_hop_on(&p))]);
}

#[test]
fn a_waiting_packet_is_dropped_with_the_network_it_was_for() {
    let (mut r, now, _) = waiting(vec![], B);
    r.router
        .set_ip_addrs(1, &[cidr(v4([10, 0, 7, 1]), 24)])
        .unwrap();
    assert_eq!(r.give(now, 1, &tells_its_address(1)), []);
}

#[test]
fn a_port_taken_out_takes_its_packets_and_neighbors_with_it() {
    let (mut r, now, p) = waiting(vec![], B);
    r.router.set_port(1, Port::UNUSED).unwrap();
    assert!(r.router.device_mut(1).is_none());
    let back = port(Wire::new(Medium::Ethernet, 1500), 1);
    r.router.set_port(1, back).unwrap();
    let after = settled_from(&mut r, now);
    assert_eq!(r.give(after, 1, &tells_its_address(1)), []);
    // The neighbor is known again, and what comes now goes.
    let sent = r.give(after, 0, &p);
    assert!(matches!(&sent[..], [(1, f)] if f[..6] == HOST && f[14..] == one_hop_on(&p)));
}

#[test]
fn what_a_port_sent_goes_with_the_port() {
    let (mut r, now, _) = waiting(vec![], B);
    r.router.set_port(0, Port::UNUSED).unwrap();
    assert_eq!(r.give(now, 1, &tells_its_address(1)), []);
}

fn settled_from(r: &mut Rig, from: u64) -> u64 {
    for step in 0..10 {
        r.poll(from + step * 500);
    }
    from + 5_000
}

#[test]
fn the_anycast_address_changes_with_the_network() {
    let mut r = rig(&[IP, IP], vec![]);
    let of_old = echo_request(packet6(A6, ula(0, 0), 100, 9));
    let of_new = echo_request(packet6(A6, ula(7, 0), 100, 9));
    assert_eq!(r.answers(0, &of_old).len(), 1);
    r.router
        .set_ip_addrs(1, &[cidr(v6(ula(7, 1)), 64), cidr(v6(ula(7, 2)), 64)])
        .unwrap();
    assert_eq!(r.answers(0, &of_new).len(), 1);
    r.router
        .set_ip_addrs(0, &[cidr(v6(ula(7, 3)), 127)])
        .unwrap();
    assert_eq!(r.answers(1, &of_old), []);
}
