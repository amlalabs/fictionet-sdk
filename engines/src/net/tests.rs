extern crate std;

use super::*;
use alloc::{vec, vec::Vec};
use fictionet_core::{FromIter, SM, Source};

type Bytes = Vec<u8>;

fn v4(last: u8) -> Address {
    Address::V4([10, 0, 0, last])
}

fn packet(to: [u8; 4], id: u16) -> Bytes {
    let mut bytes = vec![0; 20];
    bytes[0] = 0x45;
    bytes[3] = 20;
    bytes[4..6].copy_from_slice(&id.to_be_bytes());
    bytes[8] = 64;
    bytes[12..16].copy_from_slice(&[10, 0, 0, 1]);
    bytes[16..20].copy_from_slice(&to);
    let mut sum = 0u32;
    for pair in bytes.chunks(2) {
        sum += u32::from(u16::from_be_bytes([pair[0], pair[1]]));
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    let check = !(sum as u16);
    bytes[10..12].copy_from_slice(&check.to_be_bytes());
    bytes
}

fn accounted(net: &Net<Bytes>) -> bool {
    let drops = net.drops();
    net.taken()
        == net.delivered() + drops.malformed + drops.unrouted + drops.full + net.held() as u64
}

#[test]
fn every_packet_is_delivered_or_dropped_at_a_counted_place() {
    let mut net = Net::new();
    let a = net.attach(Link { delay: 3, holds: 2 });
    let b = net.attach(Link { delay: 4, holds: 2 });
    net.route(v4(1), a);
    net.route(v4(2), b);
    let mut sent = vec![
        packet([10, 0, 0, 2], 1),
        packet([10, 0, 0, 2], 2),
        packet([10, 0, 0, 2], 3),
        packet([10, 0, 0, 9], 4),
        vec![0x45, 0, 0],
        packet([10, 0, 0, 1], 5),
    ]
    .into_iter();
    net.at(a).step(Time(0), &mut FromIter(&mut sent));
    assert!(accounted(&net));
    let drops = net.drops();
    assert_eq!(drops.full, 1);
    assert_eq!(drops.unrouted, 1);
    assert_eq!(drops.malformed, 1);
    assert_eq!(net.held(), 3);
    assert!(
        net.at(b).next().is_none(),
        "nothing is due before both delays"
    );
    assert_eq!(
        net.step(Time(6), &mut FromIter(core::iter::empty())),
        Some(Time(6))
    );
    assert!(
        net.at(b).next().is_none(),
        "the far link adds its own delay"
    );
    net.step(Time(7), &mut FromIter(core::iter::empty()));
    let first = net.at(b).next();
    let second = net.at(b).next();
    assert!(net.at(b).next().is_none());
    assert_eq!(
        first.map(|p| p[5]),
        Some(1),
        "packets leave in the order taken"
    );
    assert_eq!(second.map(|p| p[5]), Some(2));
    assert_eq!(net.at(a).next().map(|p| p[5]), Some(5));
    assert!(accounted(&net));
    assert_eq!(net.held(), 0);
}

#[test]
fn a_link_that_is_not_pulled_holds_and_then_drops_and_frees_on_pull() {
    let mut net = Net::new();
    let a = net.attach(Link { delay: 0, holds: 1 });
    let b = net.attach(Link { delay: 1, holds: 1 });
    net.route(v4(2), b);
    for id in 0..5 {
        net.at(a).step(
            Time(u64::from(id)),
            &mut FromIter([packet([10, 0, 0, 2], id)].into_iter()),
        );
        assert!(accounted(&net));
    }
    assert_eq!(net.drops().full, 4);
    assert!(net.at(b).next().is_some());
    net.at(a).step(
        Time(9),
        &mut FromIter([packet([10, 0, 0, 2], 9)].into_iter()),
    );
    assert_eq!(net.drops().full, 4, "a pulled packet frees its place");
    assert!(accounted(&net));
}

#[test]
fn the_network_wakes_for_the_next_packet_due() {
    let mut net = Net::new();
    let a = net.attach(Link { delay: 2, holds: 4 });
    let b = net.attach(Link { delay: 3, holds: 4 });
    net.route(v4(2), b);
    net.at(a).step(
        Time(10),
        &mut FromIter([packet([10, 0, 0, 2], 1)].into_iter()),
    );
    net.at(a).step(
        Time(11),
        &mut FromIter([packet([10, 0, 0, 2], 2)].into_iter()),
    );
    assert_eq!(
        net.step(Time(12), &mut FromIter(core::iter::empty())),
        Some(Time(15))
    );
    assert_eq!(
        net.step(Time(15), &mut FromIter(core::iter::empty())),
        Some(Time(15))
    );
    assert_eq!(
        net.step(Time(15), &mut FromIter(core::iter::empty())),
        Some(Time(16))
    );
}
