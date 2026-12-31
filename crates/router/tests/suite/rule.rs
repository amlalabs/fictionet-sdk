//! The program's own say on every packet.

use fictionet_router::{Hop, Origin, Packet, Refusal};

use super::ethernet::{sent_in, settled};
use super::options::{around, with_options};
use super::*;

const LAN: usize = 0;
const GUESTS: usize = 1;
const WAN: usize = 2;
/// A machine on the internet.
const WEB: [u8; 4] = [198, 51, 100, 1];
const GUEST: [u8; 4] = B;
const HOME: [u8; 4] = A;

/// Nothing from the guests goes to the local network.
const fn guests_stay_out(packet: &mut Packet<'_>, hop: &mut Hop) -> Result<(), Refusal> {
    match (packet.origin(), hop) {
        (Origin::Port(GUESTS), Hop::Port { port: LAN, .. }) => Err(Refusal::Drop),
        _ => Ok(()),
    }
}

fn gateway<R: Rule>(rule: R) -> Rig<R> {
    let provider = route(WAN, cidr(v4([0; 4]), 0), v4([10, 0, 2, 9]));
    rig_with(&[IP, IP, IP], vec![provider], rule)
}

#[test]
fn guests_reach_the_internet_and_nothing_of_theirs_the_local_network() {
    let mut r = gateway(guests_stay_out);
    let out = packet4(GUEST, WEB, 60, 0, 9);
    assert_eq!(r.answers(GUESTS, &out), [(WAN, one_hop_on(&out))]);
    let across = packet4(GUEST, HOME, 60, 0, 9);
    assert_eq!(r.answers(GUESTS, &across), []);
    assert_eq!(r.router.counts(GUESTS).unwrap().refused, 1);
    let back = packet4(HOME, GUEST, 60, 0, 9);
    assert_eq!(r.answers(LAN, &back), [(GUESTS, one_hop_on(&back))]);
}

#[test]
fn a_forged_source_gets_no_message_of_the_routers_into_the_local_network() {
    let mut r = gateway(guests_stay_out);
    let expired = packet4(HOME, WEB, 60, 0, 1);
    let ping = echo_request(packet4(HOME, [10, 0, 1, 1], 60, 0, 9));
    let nowhere = packet6(A6, 0x2001_0db8 << 96, 100, 9);
    for p in [&expired, &ping, &nowhere] {
        assert_eq!(r.answers(GUESTS, p), []);
    }
    // The guest's own errors and replies reach it.
    let expired = packet4(GUEST, WEB, 60, 0, 1);
    let sent = r.answers(GUESTS, &expired);
    assert_eq!((sent[0].0, sent[0].1[20]), (GUESTS, 11));
    let ping = echo_request(packet4(GUEST, [10, 0, 1, 1], 60, 0, 9));
    let sent = r.answers(GUESTS, &ping);
    assert_eq!((sent[0].0, sent[0].1[20]), (GUESTS, 0));
}

#[test]
fn a_source_route_leads_no_guest_into_the_local_network() {
    let own = [10, 0, 1, 1];
    // Straight there, and by another of the router's addresses.
    let straight = around(&[131, 7, 4], HOME, &[]);
    let around_the_corner = around(&[137, 11, 4, 10, 0, 0, 1], HOME, &[]);
    for options in [&straight, &around_the_corner] {
        let p = with_options(GUEST, own, options, 9);
        let mut r = gateway(guests_stay_out);
        assert_eq!(r.answers(GUESTS, &p), []);
        assert_eq!(r.router.counts(GUESTS).unwrap().refused, 1);
        // The same packet gets there when no rule keeps it out.
        let mut open = gateway(());
        let sent = open.answers(GUESTS, &p);
        assert!(matches!(&sent[..], [(LAN, f)] if f[16..20] == HOME));
    }
}

/// Whether `octets` is an IPv4 packet carrying a loose (131) or strict (137)
/// source route option.
fn has_ipv4_source_route(octets: &[u8]) -> bool {
    if octets.len() < 20 || (octets[0] >> 4) != 4 {
        return false;
    }
    let header_len = usize::from(octets[0] & 0x0f) * 4;
    if header_len <= 20 || header_len > octets.len() {
        return false;
    }
    let mut at = 20;
    while at < header_len {
        match octets[at] {
            0 => break,
            1 => at += 1,
            131 | 137 => return true,
            _ => {
                if at + 1 >= header_len {
                    break;
                }
                let len = usize::from(octets[at + 1]);
                if len < 2 || at + len > header_len {
                    break;
                }
                at += len;
            }
        }
    }
    false
}

#[test]
fn a_rule_can_read_and_drop_ipv4_source_routes() {
    let own = [10, 0, 1, 1];
    let mut seen_destinations = Vec::new();
    let mut seen_hops = Vec::new();
    let drop_source_routes = |packet: &mut Packet<'_>, hop: &mut Hop| {
        if has_ipv4_source_route(packet.octets()) {
            seen_destinations.push(packet.destination());
            seen_hops.push(*hop);
            return Err(Refusal::Drop);
        }
        Ok(())
    };
    let mut r = gateway(drop_source_routes);

    // Loose, strict, and loose after NOP + Record Route.
    let loose = around(&[131, 7, 4], HOME, &[]);
    let strict = around(&[137, 7, 4], HOME, &[]);
    let after_other = around(&[1, 7, 7, 8, 1, 2, 3, 4, 131, 7, 4], HOME, &[]);
    for options in [&loose, &strict, &after_other] {
        let p = with_options(GUEST, own, options, 9);
        assert_eq!(r.answers(GUESTS, &p), []);
    }
    assert_eq!(r.router.counts(GUESTS).unwrap().refused, 3);

    // Plain IPv4, IPv4 with another option whose payload contains 131/137, and
    // IPv6 all pass untouched.
    let plain = packet4(GUEST, HOME, 60, 0, 9);
    assert_eq!(r.answers(GUESTS, &plain), [(LAN, one_hop_on(&plain))]);
    let record_only = with_options(GUEST, HOME, &[7, 7, 8, 131, 137, 0, 1], 9);
    let sent = r.answers(GUESTS, &record_only);
    assert!(matches!(&sent[..], [(LAN, f)] if f[16..20] == HOME));
    let v6_packet = packet6(B6, A6, 100, 9);
    assert_eq!(
        r.answers(GUESTS, &v6_packet),
        [(LAN, one_hop_on(&v6_packet))]
    );

    drop(r);
    // Before the packet leaves, Packet::destination still reports the arriving
    // IP header destination (the router's own address), while Hop already names
    // the next address from the source route.
    assert_eq!(seen_destinations, [v4(own), v4(own), v4(own)]);
    let to_home = Hop::Port {
        port: LAN,
        address: v4(HOME),
    };
    assert_eq!(seen_hops, [to_home, to_home, to_home]);
}

/// Guests send only from their own addresses.
struct GuestsAreGuests;

impl Rule for GuestsAreGuests {
    fn received(&mut self, packet: &mut Packet<'_>) -> Result<(), Refusal> {
        let Address::V4(source) = packet.source() else {
            return Ok(());
        };
        // The router's own messages to a guest come from the router.
        let is_forged = source[..3] != [10, 0, 1];
        if packet.origin() == Origin::Port(GUESTS) && is_forged {
            return Err(Refusal::Drop);
        }
        Ok(())
    }
}

#[test]
fn a_rule_stops_a_forged_source() {
    let mut r = gateway(GuestsAreGuests);
    let forged = packet4(HOME, WEB, 60, 0, 9);
    assert_eq!(r.answers(GUESTS, &forged), []);
    let own = packet4(GUEST, WEB, 60, 0, 9);
    assert_eq!(r.answers(GUESTS, &own), [(WAN, one_hop_on(&own))]);
}

/// Sends every packet that came in to `to`.
fn always(to: Hop) -> impl Rule + Clone {
    move |_: &mut Packet<'_>, hop: &mut Hop| {
        *hop = to;
        Ok(())
    }
}

#[test]
fn a_rule_sends_a_packet_elsewhere() {
    let mut r = gateway(always(Hop::Port {
        port: GUESTS,
        address: v4(GUEST),
    }));
    let p = packet4(HOME, WEB, 60, 0, 9);
    assert_eq!(r.answers(LAN, &p), [(GUESTS, one_hop_on(&p))]);
}

#[test]
fn a_hop_that_is_none_drops_the_packet() {
    let port = |port, address| Hop::Port { port, address };
    for hop in [port(3, v4(GUEST)), port(GUESTS, v6(B6)), Hop::Host] {
        let mut r = gateway(always(hop));
        assert_eq!(r.answers(LAN, &packet4(HOME, WEB, 60, 0, 9)), []);
        assert_eq!(r.router.counts(LAN).unwrap().no_port, 1);
    }
}

/// Refuses every packet at one of the two calls, and counts the calls.
#[derive(Default)]
struct Refuses {
    at_routed: bool,
    received: usize,
    routed: usize,
}

impl Rule for Refuses {
    fn received(&mut self, _: &mut Packet<'_>) -> Result<(), Refusal> {
        self.received += 1;
        if self.at_routed {
            Ok(())
        } else {
            Err(Refusal::Reject)
        }
    }

    fn routed(&mut self, _: &mut Packet<'_>, _: &mut Hop) -> Result<(), Refusal> {
        self.routed += 1;
        Err(Refusal::Reject)
    }
}

#[test]
fn the_message_about_a_rejected_packet_causes_no_other() {
    for at_routed in [false, true] {
        let mut r = gateway(Refuses {
            at_routed,
            ..Refuses::default()
        });
        for p in [packet4(HOME, WEB, 60, 0, 9), packet6(A6, B6, 100, 9)] {
            assert_eq!(r.answers(LAN, &p), []);
        }
        // Two packets and a message about each, all of them refused.
        let calls = (r.router.rule().received, r.router.rule().routed);
        assert_eq!(calls, (4, if at_routed { 4 } else { 0 }));
    }
}

#[test]
fn the_sender_of_a_rejected_packet_is_told() {
    let reject = |packet: &mut Packet<'_>, _: &mut Hop| match packet.origin() {
        Origin::Port(LAN) if packet.protocol()? == fictionet_net::address::IpProtocol::Udp => {
            Err(Refusal::Reject)
        }
        _ => Ok(()),
    };
    let mut r = gateway(reject);
    let p = packet4(HOME, WEB, 60, 0, 9);
    let sent = r.answers(LAN, &p);
    assert!(matches!(&sent[..], [(LAN, e)] if e[16..20] == HOME && e[20..22] == [3, 13]));
    assert_eq!(sent[0].1[28..], p);
    let p = packet6(A6, B6, 100, 9);
    let sent = r.answers(LAN, &p);
    assert!(matches!(&sent[..], [(LAN, e)] if e[40..42] == [1, 1]));
    assert_eq!(r.router.counts(LAN).unwrap().refused, 2);
}

#[test]
fn the_second_of_two_rules_sees_what_the_first_let_pass_as_it_left_it() {
    let first = |packet: &mut Packet<'_>, _: &mut Hop| {
        let mut flow = packet.flow()?.ok_or(Refusal::Drop)?;
        if flow.source.port == 1 {
            return Err(Refusal::Drop);
        }
        flow.source.port = 7;
        packet.set_flow(flow)
    };
    let mut seen = Vec::new();
    let second = |packet: &mut Packet<'_>, _: &mut Hop| {
        seen.push(packet.flow()?.unwrap().source.port);
        Ok(())
    };
    let mut r = gateway((first, second));
    let mut p = packet4(HOME, GUEST, 60, 0, 9);
    p[26..28].fill(0);
    for port in [1, 2] {
        p[20..22].copy_from_slice(&[0, port]);
        let sent = r.answers(LAN, &p);
        assert_eq!(sent.len(), usize::from(port - 1));
        assert!(sent.iter().all(|(_, f)| f[20..22] == [0, 7]));
    }
    drop(r);
    assert_eq!(seen, [7]);
}

/// Changes its mind each time it is asked.
fn fickle() -> impl Rule {
    let mut asked = 0;
    move |_: &mut Packet<'_>, hop: &mut Hop| {
        asked += 1;
        match asked % 4 {
            0 => return Err(Refusal::Drop),
            1 => *hop = Hop::Host,
            2 => return Err(Refusal::Reject),
            _ => {}
        }
        Ok(())
    }
}

#[test]
fn a_rule_that_changes_its_mind_does_not_hold_the_router_up() {
    let mut r = gateway(fickle());
    for ms in 0..50 {
        for port in [LAN, GUESTS, WAN] {
            r.give(ms, port, &packet4(HOME, GUEST, 60, 0, 2));
        }
        r.router.set_routes(vec![]).unwrap();
        r.poll(ms);
    }
}

#[test]
fn a_new_rule_finds_no_packet_waiting() {
    let mut r = gateway(guests_stay_out as fn(&mut Packet<'_>, &mut Hop) -> _);
    r.wire(WAN).room = 0;
    let p = packet4(HOME, WEB, 60, 0, 9);
    assert_eq!(r.answers(LAN, &p), []);
    r.router.set_rule(|_, _| Ok(()));
    r.wire(WAN).room = 9;
    assert_eq!(r.poll(1), []);
    assert_eq!(r.router.counts(LAN).unwrap().changed, 1);
}

/// Notes the time of every packet it sees come in.
#[derive(Default)]
struct Times(Vec<Instant>);

impl Rule for Times {
    fn received(&mut self, packet: &mut Packet<'_>) -> Result<(), Refusal> {
        self.0.push(packet.time());
        Ok(())
    }
}

#[test]
fn a_message_of_the_routers_has_the_time_it_was_written() {
    let mut r = gateway(Times::default());
    let request = echo_request(packet4([10, 0, 0, 1], [10, 0, 1, 1], 60, 0, 9));
    r.router
        .transmit(at_ms(1), request.len())
        .unwrap()
        .copy_from_slice(&request);
    assert!(r.router.receive(at_ms(5)).is_none());
    r.router.send();
    assert_eq!(r.router.rule().0, [at_ms(1), at_ms(5)]);
}

/// Gives every packet that is routed the router's own link-local address.
fn from_the_router(packet: &mut Packet<'_>, _: &mut Hop) -> Result<(), Refusal> {
    let Some(mut flow) = packet.flow()? else {
        return Ok(());
    };
    flow.source.address = v6(LINK_LOCAL);
    packet.set_flow(flow)
}

#[test]
fn an_error_to_the_routers_own_link_local_address_stays_inside() {
    let mut r = rig_with(&[ETHERNET, IP], vec![], from_the_router);
    let now = settled(&mut r);
    let expired = packet6(A6, B6, 100, 1);
    assert_eq!(r.give(now, 0, &sent_in(0, &expired)), []);
}
