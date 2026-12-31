//! What a rule reads of a packet's conversation, and what it writes.

use fictionet_core::Endpoint;
use fictionet_net::address::IpProtocol;
use fictionet_router::{Flow, Hop, Packet, Refusal};

use super::*;

type Read = (Result<IpProtocol, Refusal>, Result<Option<Flow>, Refusal>);

/// What a rule reads of `p`, whose hop count is not used up.
fn read(p: &[u8]) -> Read {
    let mut seen = Vec::new();
    let look = |packet: &mut Packet<'_>, _: &mut Hop| {
        seen.push((packet.protocol(), packet.flow()));
        Err(Refusal::Drop)
    };
    let mut r = rig_with(&[IP, IP], vec![], look);
    assert_eq!(r.answers(0, p), []);
    drop(r);
    seen[0]
}

const fn flow(protocol: IpProtocol, source: (Address, u16), destination: (Address, u16)) -> Flow {
    Flow {
        protocol,
        source: Endpoint::new(source.0, source.1),
        destination: Endpoint::new(destination.0, destination.1),
    }
}

/// `p` after a rule gave it the flow `new`, one hop on.
fn written(p: &[u8], new: Flow) -> Vec<u8> {
    let rule = move |packet: &mut Packet<'_>, _: &mut Hop| {
        packet.set_flow(new)?;
        assert_eq!(packet.flow(), Ok(Some(new)));
        assert_eq!(packet.destination(), new.destination.address);
        Ok(())
    };
    let mut r = rig_with(&[IP, IP], vec![], rule);
    let [(1, sent)] = &r.answers(0, p)[..] else {
        panic!("not sent");
    };
    sent.clone()
}

/// The checksum of the TCP, UDP or `ICMPv6` part of `p`, from `at`, with its
/// pseudo-header: zero when it is right.
fn with_pseudo(p: &[u8], protocol: u8, at: usize) -> u16 {
    let ends = if p[0] >> 4 == 4 { 12..20 } else { 8..40 };
    let mut bytes = p[ends].to_vec();
    bytes.extend([0, protocol]);
    bytes.extend(((p.len() - at) as u16).to_be_bytes());
    bytes.extend(&p[at..]);
    checksum(&bytes)
}

/// `p`, a packet with its header of `protocol` at `at`, between two ports and
/// with a good checksum.
fn between(mut p: Vec<u8>, protocol: u8, at: usize, ports: (u16, u16)) -> Vec<u8> {
    let sum = at + if protocol == 6 { 16 } else { 6 };
    let field = if p[0] >> 4 == 4 { 9 } else { 6 };
    p[field] = protocol;
    if p[0] >> 4 == 4 {
        seal(&mut p);
    }
    p[at..at + 2].copy_from_slice(&ports.0.to_be_bytes());
    p[at + 2..at + 4].copy_from_slice(&ports.1.to_be_bytes());
    p[sum..sum + 2].fill(0);
    let right = with_pseudo(&p, protocol, at);
    p[sum..sum + 2].copy_from_slice(&right.to_be_bytes());
    p
}

/// `p`, an IPv6 packet, with these octets after its fixed header, which now
/// names `next`.
fn with_headers(p: &[u8], next: u8, headers: &[u8]) -> Vec<u8> {
    let mut p = [&p[..40], headers, &p[40..]].concat();
    let len = (p.len() - 40) as u16;
    p[4..6].copy_from_slice(&len.to_be_bytes());
    p[6] = next;
    p
}

const TCP: u8 = 6;
const UDP: u8 = 17;

#[test]
fn a_rule_reads_the_ports_of_tcp_and_udp() {
    for (number, protocol) in [(TCP, IpProtocol::Tcp), (UDP, IpProtocol::Udp)] {
        let p = between(packet4(A, B, 60, 0, 9), number, 20, (1000, 22));
        let is = flow(protocol, (v4(A), 1000), (v4(B), 22));
        assert_eq!(read(&p), (Ok(protocol), Ok(Some(is))));
        let p = between(packet6(A6, B6, 80, 9), number, 40, (1000, 22));
        let is = flow(protocol, (v6(A6), 1000), (v6(B6), 22));
        assert_eq!(read(&p), (Ok(protocol), Ok(Some(is))));
        // Behind Destination Options, an Authentication Header, and in the
        // first of several fragments.
        let options = with_headers(&p, 60, &[number, 0, 1, 4, 0, 0, 0, 0]);
        let mut ah = [0; 16];
        ah[..2].copy_from_slice(&[number, 2]);
        let ah = with_headers(&p, 51, &ah);
        let first = with_headers(&p, 44, &[number, 0, 0, 1, 0, 0, 0, 9]);
        for p in [options, ah, first] {
            assert_eq!(read(&p), (Ok(protocol), Ok(Some(is))));
        }
    }
}

#[test]
fn a_protocol_without_ports_has_no_flow() {
    let mut p = packet4(A, B, 60, 0, 9);
    p[9] = 47;
    seal(&mut p);
    assert_eq!(read(&p), (Ok(IpProtocol::Unknown(47)), Ok(None)));
    // Also in a later fragment, which has none to hide.
    p[7] = 9;
    seal(&mut p);
    assert_eq!(read(&p), (Ok(IpProtocol::Unknown(47)), Ok(None)));
    let mut p = packet6(A6, B6, 80, 9);
    p[6] = 59;
    assert_eq!(read(&p), (Ok(IpProtocol::Ipv6NoNxt), Ok(None)));
    p[6] = 50;
    assert_eq!(read(&p), (Ok(IpProtocol::IpSecEsp), Ok(None)));
    // A Router Solicitation.
    p[6] = 58;
    p[40] = 133;
    assert_eq!(read(&p), (Ok(IpProtocol::Icmpv6), Ok(None)));
}

#[test]
fn what_hides_its_ports_is_refused() {
    let hidden = Err(Refusal::Drop);
    let later = packet4(A, B, 60, 3, 9);
    assert_eq!(read(&later), (Ok(IpProtocol::Udp), hidden));
    let cut = packet4(A, B, 23, 0, 9);
    assert_eq!(read(&cut), (Ok(IpProtocol::Udp), hidden));
    let p = packet6(A6, B6, 80, 9);
    let later = with_headers(&p, 44, &[TCP, 0, 0, 8, 0, 0, 0, 9]);
    assert_eq!(read(&later), (Ok(IpProtocol::Tcp), hidden));
}

#[test]
fn what_hides_its_protocol_is_refused() {
    let hidden = (Err(Refusal::Drop), Err(Refusal::Drop));
    let p = packet6(A6, B6, 40, 9);
    // A first fragment that ends inside its Destination Options, and the
    // fragment after it, which starts with more of them.
    let first = with_headers(&p, 44, &[60, 0, 0, 1, 0, 0, 0, 9, TCP, 1, 1, 4, 0, 0, 0, 0]);
    assert_eq!(read(&first), hidden);
    let later = with_headers(&p, 44, &[60, 0, 0, 8, 0, 0, 0, 9, 1, 2, 3, 4, 5, 6, 7, 8]);
    assert_eq!(read(&later), hidden);
}

#[test]
fn a_new_flow_goes_into_the_packet_and_its_checksums() {
    for (number, protocol) in [(TCP, IpProtocol::Tcp), (UDP, IpProtocol::Udp)] {
        for (len, source) in [(60, 80), (61, 65_535)] {
            let p = between(packet4(A, B, len, 0, 9), number, 20, (1000, 22));
            let new = flow(
                protocol,
                (v4([10, 0, 0, 77]), source),
                (v4([10, 0, 1, 5]), 23),
            );
            let sent = written(&p, new);
            assert_eq!(checksum(&sent[..20]), 0);
            assert_eq!(with_pseudo(&sent, number, 20), 0);
            assert_eq!(sent[12..20], [10, 0, 0, 77, 10, 0, 1, 5]);
            assert_eq!(sent[28..36], p[28..36]);
            assert_eq!(read(&sent).1, Ok(Some(new)));

            let p = between(packet6(A6, B6, len + 20, 9), number, 40, (1000, 22));
            let new = flow(protocol, (v6(ula(0, 77)), source), (v6(ula(1, 5)), 23));
            let sent = written(&p, new);
            assert_eq!(with_pseudo(&sent, number, 40), 0);
            assert_eq!(read(&sent).1, Ok(Some(new)));
        }
    }
}

#[test]
fn a_checksum_that_is_wrong_or_left_out_stays_so() {
    let mut p = between(packet4(A, B, 60, 0, 9), UDP, 20, (1000, 22));
    let new = flow(IpProtocol::Udp, (v4(A), 5), (v4(B), 6));
    p[40] ^= 1;
    assert_ne!(with_pseudo(&written(&p, new), UDP, 20), 0);
    p[26..28].fill(0);
    assert_eq!(written(&p, new)[26..28], [0, 0]);
}

#[test]
fn an_echo_has_its_identifier_on_the_side_that_asked() {
    let mut p = packet4(A, B, 60, 0, 9);
    p[24..26].copy_from_slice(&[1, 2]);
    let request = echo_request(p);
    let is = flow(IpProtocol::Icmp, (v4(A), 0x102), (v4(B), 0));
    assert_eq!(read(&request), (Ok(IpProtocol::Icmp), Ok(Some(is))));
    let mut p = packet6(A6, B6, 80, 9);
    p[44..46].copy_from_slice(&[1, 2]);
    let mut reply = echo_request(p);
    let is = flow(IpProtocol::Icmpv6, (v6(A6), 0x102), (v6(B6), 0));
    assert_eq!(read(&reply), (Ok(IpProtocol::Icmpv6), Ok(Some(is))));
    let new = flow(IpProtocol::Icmpv6, (v6(ula(0, 7)), 9), (v6(B6), 0));
    let sent = written(&reply, new);
    assert_eq!(checksum6(&sent[8..24], &sent[24..40], &sent[40..]), 0);
    assert_eq!(read(&sent).1, Ok(Some(new)));
    reply[40] = 129;
    let is = flow(IpProtocol::Icmpv6, (v6(A6), 0), (v6(B6), 0x102));
    assert_eq!(read(&reply).1, Ok(Some(is)));

    let new = flow(IpProtocol::Icmp, (v4([10, 0, 0, 7]), 9), (v4(B), 0));
    let sent = written(&request, new);
    assert_eq!((checksum(&sent[..20]), checksum(&sent[20..])), (0, 0));
    assert_eq!(read(&sent).1, Ok(Some(new)));
}

/// An ICMP error from `from` to the source of `about`, which it quotes.
fn error_about(from: Address, about: &[u8]) -> Vec<u8> {
    match from {
        Address::V4(from) => {
            let to = about[12..16].try_into().unwrap();
            let mut p = packet4(from, to, 28 + about.len(), 0, 9);
            p[9] = 1;
            seal(&mut p);
            p[20..28].copy_from_slice(&[3, 3, 0, 0, 0, 0, 0, 0]);
            p[28..].copy_from_slice(about);
            let sum = checksum(&p[20..]);
            p[22..24].copy_from_slice(&sum.to_be_bytes());
            p
        }
        Address::V6(from) => {
            let to = u128::from_be_bytes(about[8..24].try_into().unwrap());
            let from = u128::from_be_bytes(from);
            let mut p = packet6(from, to, 48 + about.len(), 9);
            p[6] = 58;
            p[40..48].copy_from_slice(&[1, 4, 0, 0, 0, 0, 0, 0]);
            p[48..].copy_from_slice(about);
            let sum = checksum6(&p[8..24], &p[24..40], &p[40..]);
            p[42..44].copy_from_slice(&sum.to_be_bytes());
            p
        }
    }
}

#[test]
fn an_error_has_the_flow_of_what_it_quotes_turned_round() {
    // B's router says that B is not there.
    let teller = v4([10, 0, 1, 7]);
    let sent = between(packet4(B, A, 60, 0, 9), TCP, 20, (22, 1000));
    // On the way to B, from A's side, only as much of it as must be quoted.
    for quoted in [&sent[..], &sent[..28]] {
        let p = error_about(v4([10, 0, 0, 7]), quoted);
        let is = flow(IpProtocol::Tcp, (v4(A), 1000), (v4(B), 22));
        assert_eq!(read(&p), (Ok(IpProtocol::Icmp), Ok(Some(is))));

        // Only the destination changes: the teller stays who it is.
        let new = flow(IpProtocol::Tcp, (v4(A), 1000), (v4([10, 0, 1, 5]), 23));
        let out = written(&p, new);
        assert_eq!(out[12..20], [10, 0, 0, 7, 10, 0, 1, 5]);
        assert_eq!((checksum(&out[..20]), checksum(&out[20..])), (0, 0));
        assert_eq!(checksum(&out[28..48]), 0);
        assert_eq!(read(&out).1, Ok(Some(new)));
        if quoted.len() == 60 {
            assert_eq!(with_pseudo(&out[28..], TCP, 20), 0);
        }
        // The source changes too, and the teller's address with it.
        let new = flow(IpProtocol::Tcp, (teller, 9), (v4(B), 22));
        assert_eq!(written(&p, new)[12..20], [10, 0, 1, 7, 10, 0, 1, 9]);
    }

    let sent = between(packet6(B6, A6, 81, 9), UDP, 40, (53, 1000));
    let p = error_about(v6(ula(0, 7)), &sent);
    let new = flow(IpProtocol::Udp, (v6(ula(0, 8)), 9), (v6(ula(1, 5)), 54));
    let out = written(&p, new);
    assert_eq!(out[8..24], ula(0, 8).to_be_bytes());
    assert_eq!(checksum6(&out[8..24], &out[24..40], &out[40..]), 0);
    assert_eq!(with_pseudo(&out[48..], UDP, 40), 0);
    assert_eq!(read(&out).1, Ok(Some(new)));
}

#[test]
fn an_error_that_hides_what_it_is_about_is_refused() {
    let hidden = Err(Refusal::Drop);
    let later = packet4(B, A, 60, 3, 9);
    let six = packet6(B6, A6, 80, 9);
    for quoted in [&later[..], &later[..19], &six, &[]] {
        let p = if quoted.len() < 20 {
            let mut p = error_about(v4([10, 0, 0, 7]), &packet4(B, A, 28, 0, 9));
            p.truncate(28 + quoted.len());
            let len = p.len() as u16;
            p[2..4].copy_from_slice(&len.to_be_bytes());
            seal(&mut p);
            p
        } else {
            let mut p = error_about(v4([10, 0, 0, 7]), &packet4(B, A, quoted.len(), 0, 9));
            p[28..].copy_from_slice(quoted);
            p
        };
        assert_eq!(read(&p), (Ok(IpProtocol::Icmp), hidden));
    }
}

#[test]
fn a_flow_the_packet_cannot_say_is_refused() {
    let udp = between(packet4(A, B, 60, 0, 9), UDP, 20, (1000, 22));
    let later = packet4(A, B, 60, 3, 9);
    // An identifier of zero is one too.
    let request = echo_request({
        let mut p = packet4(A, B, 60, 0, 9);
        p[24..26].fill(0);
        p
    });
    let (a, b) = ((v4(A), 1), (v4(B), 2));
    for (p, new) in [
        (&udp, flow(IpProtocol::Tcp, a, b)),
        (&udp, flow(IpProtocol::Udp, (v6(A6), 1), (v6(B6), 2))),
        (&udp, flow(IpProtocol::Udp, a, (v6(B6), 2))),
        (&later, flow(IpProtocol::Udp, a, b)),
        (&request, flow(IpProtocol::Icmp, a, b)),
        (&request, flow(IpProtocol::Icmp, (v4(A), 0), b)),
    ] {
        let rule = move |packet: &mut Packet<'_>, _: &mut Hop| {
            let before = packet.flow();
            assert_eq!(packet.set_flow(new), Err(Refusal::Drop));
            assert_eq!(packet.flow(), before);
            Ok(())
        };
        let mut r = rig_with(&[IP, IP], vec![], rule);
        assert_eq!(r.answers(0, p), [(1, one_hop_on(p))]);
    }
    let new = flow(IpProtocol::Icmp, a, (v4(B), 0));
    assert_eq!(read(&written(&request, new)).1, Ok(Some(new)));
}

/// Asks for a flow of another protocol in one of its two calls, and counts the calls.
#[derive(Default)]
struct AsksForTcp {
    at_routed: bool,
    received: usize,
    routed: usize,
}

fn to_tcp(packet: &mut Packet<'_>) -> Result<(), Refusal> {
    packet.set_flow(flow(IpProtocol::Tcp, (v4(A), 1), (v4(B), 2)))
}

impl Rule for AsksForTcp {
    fn received(&mut self, packet: &mut Packet<'_>) -> Result<(), Refusal> {
        self.received += 1;
        if self.at_routed {
            Ok(())
        } else {
            to_tcp(packet)
        }
    }

    fn routed(&mut self, packet: &mut Packet<'_>, _: &mut Hop) -> Result<(), Refusal> {
        self.routed += 1;
        to_tcp(packet)
    }
}

#[test]
fn a_rule_that_passes_on_that_a_flow_cannot_be_written_drops_the_packet() {
    let udp = between(packet4(A, B, 60, 0, 9), UDP, 20, (1000, 22));
    for at_routed in [false, true] {
        let rule = AsksForTcp {
            at_routed,
            ..AsksForTcp::default()
        };
        let mut r = rig_with(&[IP, IP], vec![], rule);
        for packets in 1..=2 {
            assert_eq!(r.answers(0, &udp), []);
            // What the rule remembers stays, though the packet is gone.
            let calls = (r.router.rule().received, r.router.rule().routed);
            assert_eq!(calls, (packets, if at_routed { packets } else { 0 }));
            assert_eq!(r.router.counts(0).unwrap().refused, packets as u64);
        }
    }
}
