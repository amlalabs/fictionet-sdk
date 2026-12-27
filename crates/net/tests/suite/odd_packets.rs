//! An `ICMPv6` Echo Request to a group, through the whole stack.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_codec::checksum::internet;
use fictionet_core::Address;
use fictionet_net::OwnedNet;
use fictionet_net::phy::Device;
use fictionet_net::time::Instant;
use fictionet_net::wire::{IpCidr, Ipv6Address};

use super::memory::{Link, links, net_at, net_limits};

const ME: [u8; 16] = [0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];
const IT: [u8; 16] = [0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2];
const ALL_NODES: [u8; 16] = [0xff, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];

/// The checksum of the `ICMPv6` message `m` from `source` to `destination`:
/// zero over a message that carries the right one.
fn checksum(source: [u8; 16], destination: [u8; 16], m: &[u8]) -> u16 {
    let length = (m.len() as u32).to_be_bytes();
    internet(&[&source[..], &destination, &length, &[0, 0, 0, 58], m].concat())
}

/// An Echo Request from `IT` to `ALL_NODES`.
fn echo_request() -> Vec<u8> {
    let mut m = vec![128, 0, 0, 0, 0, 1, 0, 1, b'p', b'i', b'n', b'g'];
    let sum = checksum(IT, ALL_NODES, &m);
    m[2..4].copy_from_slice(&sum.to_be_bytes());
    let head = [0x60, 0, 0, 0, 0, 12, 58, 64];
    [&head[..], &IT, &ALL_NODES, &m].concat()
}

/// The packets the host sends at `ms`.
fn sent(net: &mut OwnedNet, link: &mut Link, far: &mut Link, ms: i64) -> Vec<Vec<u8>> {
    let now = Instant::from_millis(ms);
    net.poll(now, link);
    let mut out = Vec::new();
    while let Some(p) = far.receive(now) {
        out.push(p.to_vec());
    }
    out
}

/// RFC 4443 section 4.2: "An Echo Reply SHOULD be sent in response to an
/// Echo Request message sent to an IPv6 multicast or anycast address. In
/// this case, the source address of the reply MUST be a unicast address
/// belonging to the interface on which the Echo Request message was
/// received." Linux answers unless `echo_ignore_multicast` is set; it is 0
/// by default (`icmpv6_echo_reply`, net/ipv6/icmp.c).
#[test]
fn an_echo_request_to_all_nodes_is_answered() {
    let (mut link, mut far) = links();
    let mut net = net_at(&mut link, 1, 1, net_limits(0, 4));
    net.set_ip_addrs(&[
        IpCidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap(),
        IpCidr::new(
            Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 1)),
            64,
        )
        .unwrap(),
    ])
    .unwrap();
    let _ = sent(&mut net, &mut link, &mut far, 10_000);

    let request = echo_request();
    let now = Instant::from_millis(10_001);
    far.transmit(now, request.len())
        .unwrap()
        .copy_from_slice(&request);
    far.send();

    let out = sent(&mut net, &mut link, &mut far, 10_001);
    let replies: Vec<_> = out.iter().filter(|p| p[6] == 58 && p[40] == 129).collect();
    assert_eq!(replies.len(), 1, "one Echo Reply: {out:?}");
    let reply = replies[0];
    assert_eq!((&reply[8..24], &reply[24..40]), (&ME[..], &IT[..]));
    assert_eq!(checksum(ME, IT, &reply[40..]), 0);
    assert_eq!(reply[44..], request[44..], "the same data");
}
