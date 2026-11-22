//! The link layer alone: Ethernet frames up, ARP answered and learned, and
//! frames to send framed for their next hop.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Layer, Takes};
use fictionet_interface_frames::Wire;
use fictionet_interface_packets::{Frame, IpInput, LinkCast};
use fictionet_layer_link::{BROADCAST, HEADER, Link, Medium};

const OURS: [u8; 6] = [2, 0, 0, 0, 0, 1];
const PEER: [u8; 6] = [2, 0, 0, 0, 0, 2];
const ME: u32 = 0x0a00_0001;
const YOU: u32 = 0x0a00_0002;

fn hop(to: u32) -> Frame<()> {
    Frame {
        next_hop: Address::v4(to),
        bytes: (),
        tos: 0,
    }
}

fn link() -> Link {
    let mut l = Link::new(Medium::Ethernet, OURS);
    l.addresses[0] = ME;
    l.addresses_len = 1;
    l
}

fn frame(to: [u8; 6], from: [u8; 6], kind: u16, payload: &[u8]) -> Vec<u8> {
    let mut f = Vec::new();
    f.extend_from_slice(&to);
    f.extend_from_slice(&from);
    f.extend_from_slice(&kind.to_be_bytes());
    f.extend_from_slice(payload);
    f
}

fn arp(op: u16, sender_link: [u8; 6], sender: u32, target_link: [u8; 6], target: u32) -> Vec<u8> {
    let mut p = vec![0, 1, 8, 0, 6, 4];
    p.extend_from_slice(&op.to_be_bytes());
    p.extend_from_slice(&sender_link);
    p.extend_from_slice(&sender.to_be_bytes());
    p.extend_from_slice(&target_link);
    p.extend_from_slice(&target.to_be_bytes());
    p
}

#[test]
fn frames_to_us_go_up_and_others_do_not() {
    let mut l = link();
    let ours = frame(OURS, PEER, 0x0800, &[0x45; 30]);
    let up = l.arrive(1, Wire { bytes: &ours });
    match up {
        Arrival::Up(r) => {
            let IpInput::Ipv4 {
                bytes,
                link: LinkCast::Unicast,
            } = r
            else {
                panic!("IPv4, to us alone");
            };
            assert_eq!(bytes, &[0x45; 30][..]);
        }
        _ => panic!("a frame to us goes up"),
    }
    let elsewhere = frame([2, 0, 0, 0, 0, 9], PEER, 0x0800, &[0x45; 30]);
    let other = l.arrive(1, Wire { bytes: &elsewhere });
    assert!(matches!(other, Arrival::Done));
    let broadcast = frame(BROADCAST, PEER, 0x86dd, &[0x60; 50]);
    let b = l.arrive(1, Wire { bytes: &broadcast });
    match b {
        Arrival::Up(r) => assert!(matches!(
            r,
            IpInput::Ipv6 {
                multicast: true,
                ..
            }
        )),
        _ => panic!("a broadcast IPv6 frame goes up"),
    }
    assert!(matches!(
        l.arrive(1, Wire { bytes: &[1, 2, 3] }),
        Arrival::Done
    ));
}

#[test]
fn an_arp_request_for_us_is_answered_and_its_sender_learned() {
    let mut l = link();
    let req = frame(BROADCAST, PEER, 0x0806, &arp(1, PEER, YOU, [0; 6], ME));
    assert!(matches!(l.arrive(5, Wire { bytes: &req }), Arrival::Done));
    assert_eq!(l.lookup(YOU, 5), Some(PEER));
    let h = l.prepare(5).expect("a reply is owed");
    let mut out = vec![0u8; h.len];
    l.emit(5, &mut out);
    assert_eq!(out, frame(PEER, OURS, 0x0806, &arp(2, OURS, ME, PEER, YOU)));
    assert!(l.prepare(5).is_none());
}

#[test]
fn an_arp_request_for_another_host_teaches_nothing_new() {
    let mut l = link();
    let req = frame(
        BROADCAST,
        PEER,
        0x0806,
        &arp(1, PEER, YOU, [0; 6], 0x0a00_0003),
    );
    l.arrive(5, Wire { bytes: &req });
    assert_eq!(
        l.lookup(YOU, 5),
        None,
        "RFC 826: no new entry unless we are the target"
    );
    assert!(l.prepare(5).is_none());
}

#[test]
fn an_unresolved_hop_asks_once_a_second_then_frames_once_answered() {
    let mut l = link();
    assert!(l.header(&hop(YOU)).is_none());
    l.want(10, &hop(YOU));
    let h = l.prepare(10).expect("an ARP request");
    let mut out = vec![0u8; h.len];
    l.emit(10, &mut out);
    assert_eq!(
        out,
        frame(BROADCAST, OURS, 0x0806, &arp(1, OURS, ME, [0; 6], YOU))
    );
    l.want(500, &hop(YOU));
    assert!(
        l.prepare(500).is_none(),
        "RFC 1122 2.3.2.1: at most one request a second"
    );
    l.want(1010, &hop(YOU));
    assert!(l.prepare(1010).is_some());
    let mut drop = vec![0u8; 42];
    l.emit(1010, &mut drop);
    let reply = frame(OURS, PEER, 0x0806, &arp(2, PEER, YOU, OURS, ME));
    l.arrive(1011, Wire { bytes: &reply });
    let h = l.header(&hop(YOU)).expect("resolved");
    assert_eq!(h.len, HEADER);
    let mut packet = vec![0u8; HEADER + 20];
    l.wrap(1011, &hop(YOU), &mut packet);
    assert_eq!(&packet[..HEADER], &frame(PEER, OURS, 0x0800, &[])[..]);
}

#[test]
fn an_ip_link_passes_packets_as_they_are() {
    let mut l = Link::new(Medium::Ip, [0; 6]);
    match l.arrive(
        1,
        Wire {
            bytes: &[0x45, 0, 0, 20],
        },
    ) {
        Arrival::Up(r) => {
            assert!(matches!(
                r,
                IpInput::Ipv4 {
                    bytes: &[0x45, 0, 0, 20],
                    ..
                }
            ));
        }
        _ => panic!("up"),
    }
    assert_eq!(l.header(&hop(YOU)).map(|h| h.len), Some(0));
}

#[test]
fn group_and_broadcast_hops_need_no_resolution() {
    let l = link();
    assert_eq!(l.destination(&Address::v4(u32::MAX), 0), Some(BROADCAST));
    assert_eq!(
        l.destination(&Address::v4(0xe000_00fb), 0),
        Some([1, 0, 0x5e, 0, 0, 0xfb])
    );
    assert_eq!(
        l.destination(&Address::v6(0xff02_0000_0000_0000_0000_0000_0000_0001), 0),
        Some([0x33, 0x33, 0, 0, 0, 1])
    );
}
