//! The ICMP errors a router sends about the packets it cannot pass on.

use fictionet_router::{Hop, Packet};

use super::*;

/// The one ICMP error in `sent`: its type, code and second word, checked to
/// go from the router's address on port 0 to the sender of `about` with as
/// much of it as fits.
pub fn error(sent: &[(usize, Vec<u8>)], about: &[u8]) -> (u8, u8, u32) {
    let [(0, e)] = sent else {
        panic!("not one answer on port 0: {sent:x?}");
    };
    let message = if about[0] >> 4 == 4 {
        assert_eq!(checksum(&e[..20]), 0);
        assert_eq!(e[9], 1);
        // It may be cut on its way, so it has an Identification.
        assert_eq!(e[6..8], [0, 0]);
        assert_ne!(e[4..6], [0, 0]);
        assert_eq!(
            (&e[12..16], &e[16..20]),
            (&[10, 0, 0, 1][..], &about[12..16])
        );
        assert_eq!(e.len(), (28 + about.len()).min(576));
        assert_eq!(checksum(&e[20..]), 0);
        &e[20..]
    } else {
        assert_eq!(e[6], 58);
        assert_eq!(e[8..24], ula(0, 1).to_be_bytes());
        assert_eq!(e[24..40], about[8..24]);
        assert_eq!(e.len(), (48 + about.len()).min(1280));
        assert_eq!(checksum6(&e[8..24], &e[24..40], &e[40..]), 0);
        &e[40..]
    };
    assert_eq!(message[8..], about[..message.len() - 8]);
    let word = u32::from_be_bytes(message[4..8].try_into().unwrap());
    (message[0], message[1], word)
}

#[test]
fn a_packet_out_of_hops_is_reported() {
    let mut r = rig(&[IP, IP], vec![]);
    for hops in [0, 1] {
        let p = packet4(A, B, 100, 0, hops);
        assert_eq!(error(&r.answers(0, &p), &p), (11, 0, 0));
        let p = packet6(A6, B6, 1500, hops);
        assert_eq!(error(&r.answers(0, &p), &p), (3, 0, 0));
    }
}

#[test]
fn a_destination_without_a_route_is_reported() {
    let mut r = rig(&[IP, IP], vec![]);
    let p = packet4(A, [192, 0, 2, 1], 1000, 0, 1);
    assert_eq!(error(&r.answers(0, &p), &p), (3, 0, 0));
    let p = packet6(A6, 0x2001_0db8 << 96, 100, 1);
    assert_eq!(error(&r.answers(0, &p), &p), (1, 0, 0));
}

#[test]
fn a_packet_too_big_for_the_next_link_is_reported() {
    let mut r = rig(&[IP, (Medium::Ip, 1300)], vec![]);
    let p = packet4(A, B, 1301, 0x4000, 64);
    assert_eq!(error(&r.answers(0, &p), &p), (3, 4, 1300));
    let p = packet6(A6, B6, 1301, 64);
    assert_eq!(error(&r.answers(0, &p), &p), (2, 0, 1300));
    let p = packet6(A6, B6, 1300, 64);
    assert_eq!(r.answers(0, &p), [(1, one_hop_on(&p))]);
}

#[test]
fn a_link_local_sender_hears_that_its_packet_stays_on_the_link() {
    let mut r = rig(&[IP, IP], vec![]);
    let p = packet6(0xfe80 << 112 | 9, B6, 100, 64);
    assert_eq!(error(&r.answers(0, &p), &p), (1, 2, 0));
}

#[test]
fn no_error_about_an_error_or_a_later_fragment() {
    let mut r = rig(&[IP, IP], vec![]);
    let mut p = packet4(A, B, 60, 0, 1);
    p[9] = 1;
    p[20] = 3;
    seal(&mut p);
    assert_eq!(r.answers(0, &p), []);
    let p = packet4(A, B, 60, 5, 1);
    assert_eq!(r.answers(0, &p), []);
    // A question is no error, whatever its code.
    let mut p = packet4(A, B, 60, 0, 1);
    p[9] = 1;
    p[20..22].copy_from_slice(&[13, 7]);
    seal(&mut p);
    assert_eq!(r.answers(0, &p).len(), 1);
    let mut p = packet6(A6, B6, 100, 1);
    p[6] = 58;
    p[40] = 1;
    assert_eq!(r.answers(0, &p), []);
    // An echo request is no error.
    p[40] = 128;
    assert_eq!(r.answers(0, &p).len(), 1);
}

#[test]
fn no_error_about_a_packet_to_or_from_a_broadcast_address() {
    let all = [10, 0, 1, 255];
    let named = route(1, cidr(v4(all), 32), v4(all));
    let mut r = rig(&[IP, IP], vec![named]);
    assert_eq!(r.answers(0, &packet4(A, all, 60, 0, 1)), []);
    assert_eq!(r.answers(0, &packet4(all, B, 60, 0, 1)), []);
    // Nor does the packet itself go on.
    assert_eq!(r.answers(0, &packet4(all, B, 60, 0, 9)), []);
}

#[test]
fn no_error_to_an_ipv4_link_local_address() {
    let mut r = rig(&[IP, IP], vec![]);
    let sender = [169, 254, 0, 9];
    assert_eq!(r.answers(0, &packet4(sender, B, 60, 0, 1)), []);
    assert_eq!(r.answers(0, &packet4(sender, [192, 0, 2, 1], 60, 0, 9)), []);
}

#[test]
fn no_error_about_a_broadcast_that_a_rule_gave_one_destination() {
    let rule = |packet: &mut Packet<'_>, _: &mut Hop| {
        let mut flow = packet.flow()?.unwrap();
        flow.destination.address = v4(B);
        packet.set_flow(flow)
    };
    let all = [10, 0, 1, 255];
    let named = route(1, cidr(v4(all), 32), v4(all));
    let mut r = rig_with(&[IP, IP], vec![named], rule);
    assert_eq!(r.answers(0, &packet4(A, all, 60, 0, 1)), []);
    assert_eq!(r.answers(0, &packet4(A, B, 60, 0, 1)).len(), 1);
}

#[test]
fn errors_are_limited_in_rate_and_passing_on_is_not() {
    let mut r = rig(&[IP, IP], vec![]);
    let late = packet4(A, B, 60, 0, 1);
    let errors: usize = (0..100).map(|_| r.answers(0, &late).len()).sum();
    assert_eq!(errors, 10);
    let good = packet4(A, B, 60, 0, 9);
    let passed: usize = (0..100).map(|_| r.answers(0, &good).len()).sum();
    assert_eq!(passed, 100);
    // Errors about what comes in on another port have their own limit.
    let other = packet4(B, A, 60, 0, 1);
    assert_eq!(r.answers(1, &other).len(), 1);
}

#[test]
fn a_link_local_packet_goes_on_to_a_machine_on_its_link() {
    // Not by the default route, to another link.
    let mut r = rig(&[IP, IP], vec![route(1, cidr(v6(0), 0), v6(B6))]);
    let [sender, other] = [9, 8].map(|host| 0xfe80 << 112 | host);
    for (from, to) in [(sender, ula(0, 8)), (A6, other), (sender, other)] {
        let p = packet6(from, to, 100, 64);
        let sent = r.answers(0, &p);
        assert!(sent.contains(&(0, one_hop_on(&p))), "{sent:x?}");
        assert!(sent.iter().all(|(port, _)| *port == 0), "{sent:x?}");
    }
}

#[test]
fn a_rule_cannot_send_a_link_local_packet_to_another_link() {
    let rule = |_: &mut Packet<'_>, hop: &mut Hop| {
        *hop = Hop::Port {
            port: 1,
            address: v6(B6),
        };
        Ok(())
    };
    let mut r = rig_with(&[IP, IP], vec![], rule);
    let p = packet6(A6, 0xfe80 << 112 | 8, 100, 64);
    assert_eq!(r.answers(0, &p), []);
}
