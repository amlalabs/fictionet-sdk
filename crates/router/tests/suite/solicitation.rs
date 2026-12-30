//! What a router learns from a Router Solicitation (RFC 4861 section 6.2.6).

use super::ethernet::{HOST, sent_in, settled};
use super::*;

fn solicitation(mac: [u8; 6], to: u128) -> Vec<u8> {
    let mut packet = packet6(B6, to, 56, 255);
    packet[6] = 58;
    packet[40..50].copy_from_slice(&[133, 0, 0, 0, 0, 0, 0, 0, 1, 1]);
    packet[50..].copy_from_slice(&mac);
    let sum = checksum6(&B6.to_be_bytes(), &to.to_be_bytes(), &packet[40..]);
    packet[42..44].copy_from_slice(&sum.to_be_bytes());
    let mut frame = sent_in(1, &packet);
    if to == fictionet_layer_link::nd::ALL_ROUTERS {
        frame[..6].copy_from_slice(&[0x33, 0x33, 0, 0, 0, 2]);
    }
    frame[6..12].copy_from_slice(&mac);
    frame
}

#[test]
fn a_router_solicitation_teaches_the_next_hop_and_updates_it() {
    let mut r = rig(&[ETHERNET, ETHERNET], vec![]);
    let now = settled(&mut r);
    let packet = packet6(A6, B6, 100, 64);
    for mac in [HOST, [2, 0, 0, 0, 2, 2]] {
        assert_eq!(r.give(now, 1, &solicitation(mac, ula(1, 1))), []);
        let sent = r.give(now, 0, &sent_in(0, &packet));
        let mut expected = sent_in(1, &one_hop_on(&packet));
        expected[..6].copy_from_slice(&mac);
        expected[6..12].copy_from_slice(&station(1));
        assert_eq!(sent, [(1, expected)]);
    }
}

#[test]
fn the_router_listens_for_solicitations_to_all_routers() {
    let mut r = rig(&[ETHERNET, ETHERNET], vec![]);
    let now = settled(&mut r);
    let ask = solicitation(HOST, fictionet_layer_link::nd::ALL_ROUTERS);
    assert_eq!(r.give(now, 1, &ask), []);
    let packet = packet6(A6, B6, 100, 64);
    let sent = r.give(now, 0, &sent_in(0, &packet));
    assert_eq!(sent.len(), 1);
    assert_eq!(&sent[0].1[..6], &HOST);
    assert_eq!(&sent[0].1[14..], one_hop_on(&packet));
}
