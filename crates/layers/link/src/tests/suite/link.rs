//! The link layer alone: Ethernet frames up, ARP answered and learned, and
//! frames to send framed for their next hop.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Layer, Pulled, Sending, Takes};
use fictionet_interface_datagrams::SendRefusal;
use fictionet_interface_frames::Wire;
use fictionet_interface_packets::{
    Address4Request, Frame, IpInput, LinkAnswer, LinkCall, LinkCast, ToIp,
};
use fictionet_layer_link::{
    Arenas, BROADCAST, Config, HEADER, Heard, Insert, KEEP_MS, Link, MIN_FRAME, Medium, NEIGHBOURS,
    OWED, OwnedLink, RETRY_MS,
};
use std::alloc::Global;

use super::{ME, OURS, PEER, YOU, arp, frame, link, made, padded};

fn hop(to: u32) -> Frame<u32> {
    Frame {
        next_hop: Address::v4(to),
        bytes: 40,
        tos: 0,
    }
}

/// The hardware address an IPv4 datagram for `to` leaves with at `now`, if
/// it can go.
fn sent_to<M: fictionet_layer_link::Memory>(l: &mut Link<M>, now: u64, to: u32) -> Option<[u8; 6]> {
    let Sending::Now(_) = l.header(&hop(to)) else {
        return None;
    };
    let mut out = [0; HEADER + 40];
    l.wrap(now, &hop(to), &mut out);
    Some(out[..6].try_into().unwrap())
}

#[test]
fn a_cached_arp_slot_is_checked_after_the_address_becomes_a_broadcast() {
    let mut link = link();
    let broadcast = 0x0a00_0003;
    let replacement = 0x0a00_0004;
    let second = [2, 0, 0, 0, 0, 3];
    assert!(!link.learn(YOU, PEER, 1, Insert::Yes, Heard::Told));
    assert!(!link.learn(broadcast, second, 1, Insert::Yes, Heard::Told));
    assert_eq!(
        link.destination_for_send(&Address::v4(broadcast)),
        Some(second)
    );

    link.set_ipv4_broadcasts(&[broadcast]);
    assert_eq!(
        link.destination_for_send(&Address::v4(broadcast)),
        Some(BROADCAST)
    );
    assert!(!link.learn(replacement, second, 1, Insert::Yes, Heard::Told));
    assert_eq!(link.destination_for_send(&Address::v4(YOU)), Some(PEER));
    assert_eq!(
        link.destination_for_send(&Address::v4(replacement)),
        Some(second)
    );
}

#[test]
fn a_cached_arp_slot_follows_expiry_resolution_and_mutable_access() {
    let mut link = link();
    let other = 0x0a00_0004;
    let second = [2, 0, 0, 0, 0, 3];
    let updated = [2, 0, 0, 0, 0, 4];
    assert!(!link.learn(YOU, PEER, 1, Insert::Yes, Heard::Told));
    assert!(!link.learn(other, second, 1, Insert::Yes, Heard::Told));
    assert_eq!(link.destination_for_send(&Address::v4(YOU)), Some(PEER));

    link.advance(1 + KEEP_MS);
    assert_eq!(link.destination_for_send(&Address::v4(YOU)), None);
    link.resolve4(1 + KEEP_MS, YOU);
    assert_eq!(link.destination(&Address::v4(YOU)), None);
    assert!(!link.learn(YOU, updated, 1 + KEEP_MS, Insert::Yes, Heard::Told));
    assert_eq!(link.destination_for_send(&Address::v4(YOU)), Some(updated));

    let slot = link.neighbours_len() - 1;
    let manual = 0x0a00_0005;
    let manual_mac = [2, 0, 0, 0, 0, 5];
    link.neighbours_mut()[slot] = fictionet_layer_link::Neighbour {
        kept: fictionet_layer_link::Kept::Resolved,
        address: manual,
        link: manual_mac,
        until: 1 + 2 * KEEP_MS,
        updated: 1 + KEEP_MS,
        changed: 1 + KEEP_MS,
        confirmed: true,
        sent: 0,
        want: fictionet_layer_link::Want::No,
        asked: fictionet_layer_link::When::Never,
        origin: fictionet_layer_link::Origin::Peer,
        failed: fictionet_layer_link::NO_NEIGHBOUR.failed,
    };
    assert_eq!(
        link.destination_for_send(&Address::v4(manual)),
        Some(manual_mac)
    );
    assert_eq!(link.neighbours()[slot].address, manual);
}

/// Every frame the link owes at `now`.
fn drain<M: fictionet_layer_link::Memory>(l: &mut Link<M>, now: u64) -> Vec<Vec<u8>> {
    let mut frames = Vec::new();
    while let Some(h) = l.prepare(now) {
        let mut out = vec![0xaa; h.len];
        l.emit(now, &mut out);
        frames.push(out);
    }
    frames
}

#[test]
fn frames_to_us_go_up_and_others_do_not() {
    let mut l = link();
    let ours = padded(OURS, PEER, 0x0800, &[0x45; 30]);
    let up = l.arrive(1, Wire { bytes: &ours });
    match up {
        Arrival::Up(r) => {
            let ToIp::Packet(IpInput::Ipv4 {
                bytes,
                link: LinkCast::Unicast,
            }) = r
            else {
                panic!("IPv4, to us alone");
            };
            assert_eq!(
                bytes,
                &ours[HEADER..],
                "the data whole, pad included: only IP can tell the pad (RFC 894)"
            );
        }
        _ => panic!("a frame to us goes up"),
    }
    let elsewhere = padded([2, 0, 0, 0, 0, 9], PEER, 0x0800, &[0x45; 30]);
    let other = l.arrive(1, Wire { bytes: &elsewhere });
    assert!(matches!(other, Arrival::Done));
    let broadcast = padded(BROADCAST, PEER, 0x86dd, &[0x60; 50]);
    let b = l.arrive(1, Wire { bytes: &broadcast });
    match b {
        Arrival::Up(r) => assert!(matches!(
            r,
            ToIp::Packet(IpInput::Ipv6 {
                multicast: true,
                ..
            })
        )),
        _ => panic!("a broadcast IPv6 frame goes up"),
    }
    assert!(matches!(
        l.arrive(1, Wire { bytes: &[1, 2, 3] }),
        Arrival::Done
    ));
}

#[test]
fn a_multicast_ipv4_frame_this_link_sent_does_not_go_up() {
    let mut l = link();
    let group = [0x01, 0x00, 0x5e, 0, 0, 1];
    let own = padded(group, OURS, 0x0800, &[0x45; 30]);
    assert!(
        matches!(l.arrive(1, Wire { bytes: &own }), Arrival::Done),
        "RFC 1112 7.3: never deliver up a multicast packet this module sent"
    );
    let peer = padded(group, PEER, 0x0800, &[0x45; 30]);
    assert!(
        matches!(
            l.arrive(1, Wire { bytes: &peer }),
            Arrival::Up(ToIp::Packet(IpInput::Ipv4 {
                link: LinkCast::Multicast,
                ..
            }))
        ),
        "a peer's multicast goes up"
    );
    let broadcast = padded(BROADCAST, OURS, 0x0800, &[0x45; 30]);
    assert!(
        matches!(l.arrive(1, Wire { bytes: &broadcast }), Arrival::Up(_)),
        "a broadcast is not a multicast packet"
    );
}

#[test]
fn an_arp_request_for_us_is_answered_and_its_sender_learned() {
    let mut l = link();
    let req = padded(BROADCAST, PEER, 0x0806, &arp(1, PEER, YOU, [0; 6], ME));
    assert!(matches!(l.arrive(5, Wire { bytes: &req }), Arrival::Done));
    assert_eq!(l.lookup(YOU, 5), Some(PEER));
    assert_eq!(
        drain(&mut l, 5),
        vec![padded(PEER, OURS, 0x0806, &arp(2, OURS, ME, PEER, YOU))],
        "RFC 826's reply, padded to 60 octets with zeros (RFC 894)"
    );
}

#[test]
fn an_arp_request_for_another_host_teaches_nothing_new() {
    let mut l = link();
    let req = padded(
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
    assert!(matches!(l.header(&hop(YOU)), Sending::Later));
    l.want(10, &hop(YOU));
    assert_eq!(
        drain(&mut l, 10),
        vec![padded(
            BROADCAST,
            OURS,
            0x0806,
            &arp(1, OURS, ME, [0; 6], YOU)
        )]
    );
    l.want(500, &hop(YOU));
    assert!(
        l.prepare(500).is_none(),
        "RFC 1122 2.3.2.1: at most one request a second"
    );
    l.want(1010, &hop(YOU));
    assert_eq!(drain(&mut l, 1010).len(), 1);
    let reply = padded(OURS, PEER, 0x0806, &arp(2, PEER, YOU, OURS, ME));
    l.arrive(1011, Wire { bytes: &reply });
    let Sending::Now(h) = l.header(&hop(YOU)) else {
        panic!("resolved")
    };
    assert_eq!((h.len, h.least), (HEADER, MIN_FRAME));
    let mut packet = vec![0u8; HEADER + 20];
    l.wrap(1011, &hop(YOU), &mut packet);
    assert_eq!(&packet[..HEADER], &frame(PEER, OURS, 0x0800, &[])[..]);
}

#[test]
fn an_ip_link_passes_packets_as_they_are() {
    let mut l = made(Medium::Ip, [0; 6], 1);
    match l.arrive(
        1,
        Wire {
            bytes: &[0x45, 0, 0, 20],
        },
    ) {
        Arrival::Up(r) => {
            assert!(matches!(
                r,
                ToIp::Packet(IpInput::Ipv4 {
                    bytes: &[0x45, 0, 0, 20],
                    ..
                })
            ));
        }
        _ => panic!("up"),
    }
    assert!(matches!(l.header(&hop(YOU)), Sending::Now(h) if h.len == 0));
}

/// The longest frame the link takes is the 1996-octet envelope on a link
/// of up to 1982 octets, and the header and a datagram of the device MTU on
/// a jumbo link: a 9000-octet link takes a 9014-octet frame and refuses one
/// octet more (RFC 9293 section 3.7.1, RFC 1122 section 3.3.2: what the MTU
/// lets TCP advertise is received).
#[test]
fn a_jumbo_link_takes_frames_up_to_its_mtu() {
    for (mtu, longest) in [
        (576, 1996),
        (1500, 1996),
        (1982, 1996),
        (1983, 1997),
        (9000, 9014),
    ] {
        let mut l = Link::new(
            &Config::DEFAULT,
            super::arenas(),
            Medium::Ethernet,
            OURS,
            super::link_sources(1),
            mtu,
        )
        .expect("the default layout");
        l.addresses[0] = ME;
        l.addresses_len = 1;
        assert_eq!(l.longest_frame(), longest, "{mtu}");
        let fits = padded(OURS, PEER, 0x0800, &vec![0x45; longest - HEADER]);
        assert!(
            matches!(l.arrive(1, Wire { bytes: &fits }), Arrival::Up(_)),
            "{mtu}: a {longest}-octet frame is taken"
        );
        let over = padded(OURS, PEER, 0x0800, &vec![0x45; longest + 1 - HEADER]);
        assert!(
            matches!(l.arrive(1, Wire { bytes: &over }), Arrival::Done),
            "{mtu}: a frame of one octet more is refused"
        );
    }
}

#[test]
fn frames_longer_than_the_receive_limit_are_dropped() {
    let mut l = link();
    let ours = padded(OURS, PEER, 0x0800, &[0x45; 100]);
    l.set_receive_limit(ours.len() - 1);
    assert!(matches!(l.arrive(1, Wire { bytes: &ours }), Arrival::Done));
    l.set_receive_limit(ours.len());
    assert!(matches!(l.arrive(1, Wire { bytes: &ours }), Arrival::Up(_)));
    let mut ip = made(Medium::Ip, [0; 6], 1);
    let packet = [0x45, 0, 0, 20];
    ip.set_receive_limit(packet.len() - 1);
    assert!(matches!(
        ip.arrive(1, Wire { bytes: &packet }),
        Arrival::Done
    ));
    ip.set_receive_limit(packet.len());
    assert!(matches!(
        ip.arrive(1, Wire { bytes: &packet }),
        Arrival::Up(_)
    ));
}

#[test]
fn group_and_broadcast_hops_need_no_resolution() {
    let mut l = link();
    let directed = 0x0a00_00ff;
    l.set_ipv4_broadcasts(&[directed]);
    assert_eq!(l.destination(&Address::v4(u32::MAX)), Some(BROADCAST));
    assert_eq!(l.destination(&Address::v4(directed)), Some(BROADCAST));
    assert_eq!(
        l.destination(&Address::v4(0xe000_00fb)),
        Some([1, 0, 0x5e, 0, 0, 0xfb])
    );
    assert_eq!(
        l.destination(&Address::v6(0xff02_0000_0000_0000_0000_0000_0000_0001)),
        Some([0x33, 0x33, 0, 0, 0, 1])
    );
    for address in [directed, u32::MAX, 0xe000_00fb] {
        assert!(!l.learn(address, PEER, 0, Insert::Yes, Heard::Told));
        assert_eq!(l.lookup(address, 0), None);
        l.resolve4(0, address);
    }
    assert!(drain(&mut l, 0).is_empty());
}

#[test]
fn requests_for_two_addresses_are_spaced_per_address() {
    let mut l = link();
    let other = 0x0a00_0003;
    l.want(0, &hop(YOU));
    l.want(10, &hop(other));
    l.want(20, &hop(YOU));
    l.want(30, &hop(other));
    let frames = drain(&mut l, 30);
    assert_eq!(
        frames.len(),
        2,
        "RFC 1122 2.3.2.1: at most one request a second per destination"
    );
    l.want(1000, &hop(YOU));
    l.want(1010, &hop(other));
    assert!(
        drain(&mut l, 1010).is_empty(),
        "both went at 30: the next a second after that"
    );
    assert_eq!(drain(&mut l, 1030).len(), 2);
}

/// An address that becomes a directed broadcast and then stops being one is
/// still asked for at most once a second (RFC 1122 section 2.3.2.1), with
/// its request answered before the change or not.
#[test]
fn an_address_that_was_a_broadcast_for_a_while_keeps_its_request_spacing() {
    let directed = 0x0a00_00ff;
    for answered in [false, true] {
        let mut l = made(Medium::Ethernet, OURS, 1);
        l.address4(Address4Request::Install(ME));
        l.want(5, &hop(directed));
        assert_eq!(drain(&mut l, 5).len(), 1, "the first request");
        if answered {
            let reply = padded(OURS, PEER, 0x0806, &arp(2, PEER, directed, OURS, ME));
            l.arrive(5, Wire { bytes: &reply });
            assert_eq!(sent_to(&mut l, 5, directed), Some(PEER));
        }

        l.set_ipv4_broadcasts(&[directed]);
        assert_eq!(sent_to(&mut l, 5, directed), Some(BROADCAST));
        assert!(drain(&mut l, 5).is_empty(), "a broadcast is not asked for");
        l.set_ipv4_broadcasts(&[]);
        assert_eq!(sent_to(&mut l, 5, directed), None, "forgotten");

        l.want(6, &hop(directed));
        assert!(
            drain(&mut l, 6).is_empty(),
            "answered {answered}: a second request 1 ms after the first"
        );
        assert_eq!(l.wake(), 5 + RETRY_MS);
        assert_eq!(drain(&mut l, 5 + RETRY_MS).len(), 1, "a second later");
    }
}

#[test]
fn a_learned_address_expires_after_the_timeout_it_is_set_to() {
    let mut l = link();
    let reply = padded(OURS, PEER, 0x0806, &arp(2, PEER, YOU, OURS, ME));
    l.arrive(0, Wire { bytes: &reply });
    assert_eq!(l.lookup(YOU, KEEP_MS - 1), Some(PEER));
    assert_eq!(
        l.lookup(YOU, KEEP_MS),
        None,
        "RFC 1122 2.3.2.1: out-of-date entries are flushed"
    );
    l.keep_ms = 5_000;
    l.arrive(100, Wire { bytes: &reply });
    assert_eq!(l.lookup(YOU, 5_099), Some(PEER));
    assert_eq!(l.lookup(YOU, 5_100), None, "the timeout is configurable");
    l.advance(5_100);
    assert!(matches!(l.header(&hop(YOU)), Sending::Later));
}

#[test]
fn a_broadcast_refreshes_a_kept_entry_whatever_its_target() {
    let mut l = link();
    let reply = padded(OURS, PEER, 0x0806, &arp(2, PEER, YOU, OURS, ME));
    l.arrive(0, Wire { bytes: &reply });
    let other = [2, 0, 0, 0, 0, 7];
    let elsewhere = padded(
        BROADCAST,
        other,
        0x0806,
        &arp(1, other, YOU, [0; 6], 0x0a00_0009),
    );
    l.arrive(50_000, Wire { bytes: &elsewhere });
    assert_eq!(
        l.lookup(YOU, 50_000 + KEEP_MS - 1),
        Some(other),
        "RFC 826's merge, and RFC 1122 2.3.2.1: the timeout restarts"
    );
}

/// RFC 5227 section 2.1.1 gives a probe the sender address zero "to avoid
/// polluting ARP caches in other hosts", and a sender with this host's address
/// is another host that uses it (section 2.4). Linux `arp_process` makes no
/// entry for either. RFC 826 answers their requests.
#[test]
fn an_arp_sender_with_no_address_or_with_ours_is_not_cached() {
    for sender in [0, ME] {
        for (op, answers) in [(1, 1), (2, 0)] {
            let mut l = link();
            let packet = arp(op, PEER, sender, [0; 6], ME);
            let f = padded(BROADCAST, PEER, 0x0806, &packet);
            l.arrive(0, Wire { bytes: &f });
            assert_eq!(l.lookup(sender, 0), None, "{sender:#x}, operation {op}");
            assert_eq!(drain(&mut l, 0).len(), answers);
        }
    }
}

/// A frame under the 60-octet minimum that its packet's own length shows
/// cut short is a fragment and goes nowhere (IEEE 802.3 4.2.4.2.2); one
/// whole by that length, as a virtual device sends it unpadded, is taken
/// as the padded frame would be.
#[test]
fn a_runt_goes_nowhere_and_a_whole_short_frame_is_taken() {
    let mut l = link();
    for len in [HEADER, MIN_FRAME - 1] {
        let mut runt = frame(OURS, PEER, 0x0800, &[0x45; 46]);
        runt.truncate(len);
        assert!(
            matches!(l.arrive(1, Wire { bytes: &runt }), Arrival::Done),
            "IEEE 802.3 4.2.4.2.2: shorter than minFrameSize is a fragment"
        );
    }
    let mut cut = frame(BROADCAST, PEER, 0x0806, &arp(1, PEER, YOU, [0; 6], ME));
    cut.truncate(HEADER + 27);
    l.arrive(1, Wire { bytes: &cut });
    assert_eq!(l.lookup(YOU, 1), None);
    assert!(l.prepare(1).is_none());
    let mut req = frame(BROADCAST, PEER, 0x0806, &arp(1, PEER, YOU, [0; 6], ME));
    req.truncate(HEADER + 28);
    l.arrive(1, Wire { bytes: &req });
    assert!(
        l.lookup(YOU, 1).is_some(),
        "the request's sender is learned"
    );
    assert!(l.prepare(1).is_some(), "and answered");
}

/// `frame` with a C-tag of control information `tci` (IEEE 802.1Q: priority,
/// drop bit and VLAN number), padded to 64.
fn tagged(to: [u8; 6], from: [u8; 6], tci: u16, kind: u16, payload: &[u8]) -> Vec<u8> {
    let mut f = Vec::new();
    f.extend_from_slice(&to);
    f.extend_from_slice(&from);
    f.extend_from_slice(&0x8100u16.to_be_bytes());
    f.extend_from_slice(&tci.to_be_bytes());
    f.extend_from_slice(&kind.to_be_bytes());
    f.extend_from_slice(payload);
    if f.len() < 64 {
        f.resize(64, 0);
    }
    f
}

#[test]
fn a_frame_of_a_vlan_goes_nowhere() {
    let mut l = link();
    for vid in [5, 0xa005, 0x0fff] {
        let ours = tagged(OURS, PEER, vid, 0x0800, &[0x45; 30]);
        assert!(
            matches!(l.arrive(1, Wire { bytes: &ours }), Arrival::Done),
            "this interface is on no VLAN"
        );
        let v6 = tagged(OURS, PEER, vid, 0x86dd, &[0x60; 40]);
        assert!(matches!(l.arrive(1, Wire { bytes: &v6 }), Arrival::Done));
        let req = tagged(BROADCAST, PEER, vid, 0x0806, &arp(1, PEER, YOU, [0; 6], ME));
        for bytes in [&req[..], &req[..HEADER + 4 + 28]] {
            assert!(matches!(l.arrive(2, Wire { bytes }), Arrival::Done));
            assert_eq!(l.lookup(YOU, 2), None, "it is not learned from");
            assert!(drain(&mut l, 2).is_empty(), "and not answered");
        }
    }
}

/// A tag of VLAN number 0 says only how urgent the frame is (IEEE 802.1Q
/// table 9-2), so the frame is taken as one with no tag, as in Linux
/// (__netif_receive_skb_core): whatever its priority, padded or short.
#[test]
fn a_frame_tagged_with_vlan_0_is_taken_as_an_untagged_one() {
    for tag in [0, 0xa000, 0x1000, 0xf000] {
        let mut l = link();
        let mut v4 = vec![0u8; 28];
        v4[0] = 0x45;
        v4[3] = 28;
        let ours = tagged(OURS, PEER, tag, 0x0800, &v4);
        for bytes in [&ours[..], &ours[..HEADER + 4 + 28]] {
            let Arrival::Up(ToIp::Packet(IpInput::Ipv4 { bytes: up, link })) =
                l.arrive(1, Wire { bytes })
            else {
                panic!("an IPv4 frame tagged {tag:#06x} goes to IP");
            };
            assert_eq!(up, &bytes[HEADER + 4..]);
            assert!(matches!(link, LinkCast::Unicast));
        }
        let mut v6 = vec![0u8; 40];
        v6[0] = 0x60;
        v6[6] = 59;
        let ours = tagged(OURS, PEER, tag, 0x86dd, &v6);
        for bytes in [&ours[..], &ours[..HEADER + 4 + 40]] {
            let Arrival::Up(ToIp::Packet(IpInput::Ipv6 {
                bytes: up,
                multicast,
            })) = l.arrive(1, Wire { bytes })
            else {
                panic!("an IPv6 frame tagged {tag:#06x} goes to IP");
            };
            assert_eq!(up, &bytes[HEADER + 4..]);
            assert!(!multicast);
        }
        let req = tagged(BROADCAST, PEER, tag, 0x0806, &arp(1, PEER, YOU, [0; 6], ME));
        for bytes in [&req[..], &req[..HEADER + 4 + 28]] {
            let mut l = link();
            assert!(matches!(l.arrive(2, Wire { bytes }), Arrival::Done));
            assert_eq!(l.lookup(YOU, 2), Some(PEER), "the sender is learned");
            let answers = drain(&mut l, 2);
            assert_eq!(answers.len(), 1, "and answered");
            assert_eq!(answers[0][12..14], [8, 6], "with no tag");
        }
        let other = tagged([2, 0, 0, 0, 0, 0x77], PEER, tag, 0x0800, &v4);
        assert!(matches!(l.arrive(3, Wire { bytes: &other }), Arrival::Done));
    }
}

/// A priority tag is outside the MTU, as in Linux (`VLAN_ETH_HLEN`): a
/// datagram of the whole device MTU is taken behind one, on a jumbo link
/// too, and a frame of one octet more than the link takes is refused.
#[test]
fn a_datagram_of_the_whole_mtu_is_taken_behind_a_priority_tag() {
    for mtu in [1500, 1978, 1979, 1983, 9000] {
        let mut l = Link::new(
            &Config::DEFAULT,
            super::arenas(),
            Medium::Ethernet,
            OURS,
            super::link_sources(1),
            mtu,
        )
        .expect("the default layout");
        l.addresses[0] = ME;
        l.addresses_len = 1;
        let mtu = mtu as usize;
        let whole = tagged(OURS, PEER, 0, 0x0800, &vec![0x45; mtu]);
        let Arrival::Up(ToIp::Packet(IpInput::Ipv4 { bytes, .. })) =
            l.arrive(1, Wire { bytes: &whole })
        else {
            panic!("{mtu}: a datagram of the MTU behind a priority tag goes to IP");
        };
        assert_eq!(bytes.len(), mtu);
        let longest = (HEADER + 4 + mtu).max(1996);
        let over = tagged(OURS, PEER, 0, 0x0800, &vec![0x45; longest + 1 - HEADER - 4]);
        assert!(
            matches!(l.arrive(1, Wire { bytes: &over }), Arrival::Done),
            "{mtu}: a tagged frame of {} octets is refused",
            longest + 1
        );
    }
}

/// One tag of type 8100 is read (rfc/link DEVIATIONS.md, Priority-tagged
/// frames): a second one behind it, or one of type 88A8, is dropped.
#[test]
fn a_second_tag_and_a_service_tag_go_nowhere() {
    let mut l = link();
    let mut inner = vec![0u8, 0, 8, 0, 0x45];
    inner.resize(46, 0);
    for kind in [0x8100, 0x88a8] {
        let twice = tagged(OURS, PEER, 0, kind, &inner);
        assert!(matches!(l.arrive(1, Wire { bytes: &twice }), Arrival::Done));
    }
    let service = padded(OURS, PEER, 0x88a8, &inner);
    assert!(matches!(
        l.arrive(1, Wire { bytes: &service }),
        Arrival::Done
    ));
}

#[test]
fn with_no_ipv4_address_arp_is_not_spoken() {
    let mut l = made(Medium::Ethernet, OURS, 1);
    let reply = padded(OURS, PEER, 0x0806, &arp(2, PEER, YOU, OURS, ME));
    l.arrive(0, Wire { bytes: &reply });
    assert_eq!(l.lookup(YOU, 0), None, "RFC 826: it speaks no protocol");
}

/// Call 6 (rfc/link DEVIATIONS.md, Adds a limit): a cache full of entries
/// peers' requests made gives up the least recently updated for a new peer
/// (Linux neigh_forced_gc takes the oldest first), and a lookup of this
/// host's goes at once.
#[test]
fn a_full_cache_gives_up_its_oldest_peer_entry() {
    let mut l = link();
    for i in 0..NEIGHBOURS as u32 {
        let peer = [2, 0, 0, 0, 1, i as u8];
        let req = padded(BROADCAST, peer, 0x0806, &arp(1, peer, YOU + i, [0; 6], ME));
        l.arrive(10 + u64::from(i), Wire { bytes: &req });
    }
    drain(&mut l, 10 + NEIGHBOURS as u64);
    let late = [2, 0, 0, 0, 2, 0];
    let req = padded(
        BROADCAST,
        late,
        0x0806,
        &arp(1, late, 0x0a00_0100, [0; 6], ME),
    );
    l.arrive(20, Wire { bytes: &req });
    assert_eq!(l.lookup(YOU, 20), None, "the oldest peer's entry gave way");
    for i in 1..NEIGHBOURS as u32 {
        assert!(l.lookup(YOU + i, 20).is_some(), "the others are kept");
    }
    assert_eq!(l.lookup(0x0a00_0100, 20), Some(late));
    assert_eq!(drain(&mut l, 20).len(), 1, "and answered");
    l.want(30, &hop(0x0a00_0200));
    assert_eq!(drain(&mut l, 30).len(), 1, "our own request goes at once");
}

/// Call 6: the address of a peer's entry that gave way is asked for at once
/// by a lookup of ours, while RFC 826's table could still hold its pair:
/// the station drops a pair at any time (`forget`), so no hold-back keeps
/// the request back.
#[test]
fn an_address_whose_place_gave_way_is_asked_for_at_once() {
    let mut l = link();
    for i in 0..NEIGHBOURS as u32 {
        let peer = [2, 0, 0, 0, 1, i as u8];
        let req = padded(BROADCAST, peer, 0x0806, &arp(1, peer, YOU + i, [0; 6], ME));
        l.arrive(10 + u64::from(i), Wire { bytes: &req });
    }
    drain(&mut l, 10 + NEIGHBOURS as u64);
    let late = [2, 0, 0, 0, 2, 0];
    let req = padded(
        BROADCAST,
        late,
        0x0806,
        &arp(1, late, 0x0a00_0100, [0; 6], ME),
    );
    l.arrive(20, Wire { bytes: &req });
    drain(&mut l, 20);
    assert_eq!(l.lookup(YOU, 20), None, "the oldest peer's entry gave way");
    l.want(30, &hop(YOU));
    let sent = drain(&mut l, 30);
    assert!(
        sent.iter().any(|f| asks_for(f, YOU)),
        "the request for it goes at once"
    );
}

#[test]
fn an_expired_entry_is_not_refreshed_by_a_packet_for_another_host() {
    let mut l = link();
    let reply = padded(OURS, PEER, 0x0806, &arp(2, PEER, YOU, OURS, ME));
    l.arrive(0, Wire { bytes: &reply });
    let other = [2, 0, 0, 0, 0, 7];
    let elsewhere = padded(
        BROADCAST,
        other,
        0x0806,
        &arp(1, other, YOU, [0; 6], 0x0a00_0009),
    );
    l.arrive(KEEP_MS, Wire { bytes: &elsewhere });
    assert_eq!(
        l.lookup(YOU, KEEP_MS),
        None,
        "out of date, flushed: RFC 826 merges only a pair its table holds"
    );
}

#[test]
fn a_request_is_spaced_from_when_it_went_and_not_sent_once_resolved() {
    let mut l = link();
    l.want(0, &hop(YOU));
    assert_eq!(drain(&mut l, 700).len(), 1, "it went at 700");
    l.want(1_200, &hop(YOU));
    assert!(
        l.prepare(1_200).is_none(),
        "RFC 1122 2.3.2.1: a second from when the last went"
    );
    assert_eq!(l.wake(), 1_700, "the link wakes when the next may go");
    let reply = padded(OURS, PEER, 0x0806, &arp(2, PEER, YOU, OURS, ME));
    l.arrive(1_300, Wire { bytes: &reply });
    assert!(
        drain(&mut l, 1_800).is_empty(),
        "resolved: RFC 826 asks only for an address the table lacks"
    );
}

#[test]
fn with_its_queue_full_the_link_leaves_arp_unread() {
    let mut l = link();
    for i in 0..OWED as u32 {
        let peer = [2, 0, 0, 0, 1, i as u8];
        let req = padded(BROADCAST, peer, 0x0806, &arp(1, peer, YOU + i, [0; 6], ME));
        l.arrive(10, Wire { bytes: &req });
    }
    let late = [2, 0, 0, 0, 2, 0];
    let req = padded(
        BROADCAST,
        late,
        0x0806,
        &arp(1, late, 0x0a00_0100, [0; 6], ME),
    );
    l.arrive(10, Wire { bytes: &req });
    assert_eq!(l.lookup(0x0a00_0100, 10), None, "not read");
    assert_eq!(drain(&mut l, 10).len(), OWED);
}

/// RFC 826 merges the sender before it reads the opcode, and a reply needs no
/// answer, so it needs no place in the queue.
#[test]
fn an_arp_reply_is_read_while_the_queue_of_frames_owed_is_full() {
    let mut l = link();
    l.want(1, &hop(YOU));
    assert_eq!(drain(&mut l, 1).len(), 1, "the request for YOU");
    for i in 0..OWED as u8 {
        let mac = [2, 0, 0, 0, 2, i];
        let request = arp(1, mac, 0x0a00_0100 + u32::from(i), [0; 6], ME);
        let f = padded(BROADCAST, mac, 0x0806, &request);
        l.arrive(2, Wire { bytes: &f });
    }
    let reply = padded(OURS, PEER, 0x0806, &arp(2, PEER, YOU, OURS, ME));
    l.arrive(2, Wire { bytes: &reply });
    assert_eq!(l.lookup(YOU, 2), Some(PEER));
    assert_eq!(drain(&mut l, 2).len(), OWED);
}

#[test]
fn ipv4_addresses_come_and_go_through_the_call() {
    let mut l = made(Medium::Ethernet, OURS, 1);
    let other = 0x0a00_0009;
    for address in [ME, other, ME] {
        assert_eq!(
            l.call(0, LinkCall::Address4(Address4Request::Install(address))),
            LinkAnswer::Done
        );
    }
    assert_eq!(l.addresses_len, 2, "an address is held once");
    assert_eq!(
        l.addresses[..2],
        [other, ME],
        "installed again, it goes last"
    );
    assert!(l.ours(ME) && l.ours(other));
    l.call(0, LinkCall::Address4(Address4Request::Withdraw(ME)));
    assert_eq!((l.addresses_len, l.addresses[0]), (1, other));
    assert!(!l.ours(ME), "withdrawn");
    l.want(10, &hop(YOU));
    let frames = drain(&mut l, 10);
    assert_eq!(
        frames,
        vec![padded(
            BROADCAST,
            OURS,
            0x0806,
            &arp(1, OURS, other, [0; 6], YOU)
        )],
        "RFC 826: ar$spa is the address that is left"
    );
    assert!(matches!(
        l.call(10, LinkCall::Parameters),
        LinkAnswer::Parameters(_)
    ));
}

/// A link's arenas in vectors, sized at run time.
pub(super) struct Heap;

impl crate::memory::closed::Closed for Heap {}

impl fictionet_layer_link::Memory for Heap {
    type Addresses = Vec<u32>;
    type Neighbours = Vec<fictionet_layer_link::Neighbour>;
    type Own = Vec<fictionet_layer_link::nd::Own>;
    type Neighbours6 = Vec<fictionet_layer_link::nd::Neighbour6>;
    type Routers6 = Vec<fictionet_layer_link::nd::Router6>;
    type Destinations6 = Vec<fictionet_layer_link::nd::Dest6>;
    type Owed = Vec<fictionet_layer_link::Owed>;
    type OwedUp = Vec<fictionet_layer_link::OwedUp>;
}

/// Arenas of vectors with the places `layout` gives for `config`, less
/// one in the arena `short` names (`None`: none short).
pub(super) fn heap(config: &Config, short: Option<usize>) -> Arenas<Heap> {
    let need = fictionet_layer_link::layout(config);
    let less = |n: usize, i: usize| if short == Some(i) { n - 1 } else { n };
    Arenas {
        addresses: vec![0; less(need.addresses, 0)],
        broadcasts: vec![0; less(need.addresses, 8)],
        neighbours: vec![fictionet_layer_link::NO_NEIGHBOUR; less(need.neighbours, 1)],
        own: vec![fictionet_layer_link::nd::NO_OWN; less(need.addresses6, 2)],
        neighbours6: vec![fictionet_layer_link::nd::NO_NEIGHBOUR6; less(need.neighbours6, 3)],
        routers6: vec![fictionet_layer_link::nd::NO_ROUTER6; less(need.routers6, 4)],
        owed: vec![fictionet_layer_link::NOTHING_OWED; less(need.owed, 5)],
        owed_up: vec![fictionet_layer_link::NOTHING_UP; less(need.owed_up, 6)],
        destinations6: vec![fictionet_layer_link::nd::NO_DEST6; less(need.destinations6, 7)],
    }
}

#[test]
fn directed_broadcasts_follow_the_configured_address_count() {
    let zero = Config {
        addresses: 0,
        ..Config::DEFAULT
    };
    let mut l = Link::new(
        &zero,
        heap(&zero, None),
        Medium::Ethernet,
        OURS,
        super::link_sources(1),
        fictionet_layer_link::MTU,
    )
    .expect("zero-address layout");
    l.set_ipv4_broadcasts(&[0x0a00_00ff]);
    assert_eq!(l.destination(&Address::v4(0x0a00_00ff)), None);
    assert_eq!(l.destination(&Address::v4(u32::MAX)), Some(BROADCAST));

    let config = Config {
        addresses: 2,
        ..Config::DEFAULT
    };
    let mut l = Link::new(
        &config,
        heap(&config, None),
        Medium::Ethernet,
        OURS,
        super::link_sources(1),
        fictionet_layer_link::MTU,
    )
    .expect("configured layout");
    let broadcasts = [0x0a00_00ff, 0x0a00_01ff, 0x0a00_02ff, 0, 0];
    assert!(!l.learn(broadcasts[0], PEER, 0, Insert::Yes, Heard::Told));
    assert_eq!(l.lookup(broadcasts[0], 0), Some(PEER));
    l.set_ipv4_broadcasts(&broadcasts);
    assert_eq!(l.lookup(broadcasts[0], 0), None);
    assert_eq!(l.destination(&Address::v4(broadcasts[0])), Some(BROADCAST));
    assert_eq!(l.destination(&Address::v4(broadcasts[1])), Some(BROADCAST));
    assert_eq!(l.destination(&Address::v4(broadcasts[2])), None);
    l.set_ipv4_broadcasts(&broadcasts[2..3]);
    assert_eq!(l.destination(&Address::v4(broadcasts[0])), None);
    assert_eq!(l.destination(&Address::v4(broadcasts[1])), None);
    assert_eq!(l.destination(&Address::v4(broadcasts[2])), Some(BROADCAST));

    let mut oversized = heap(&config, None);
    oversized.broadcasts = vec![0; 4];
    let mut l = Link::new(
        &config,
        oversized,
        Medium::Ethernet,
        OURS,
        super::link_sources(1),
        fictionet_layer_link::MTU,
    )
    .expect("oversized broadcasts arena");
    l.set_ipv4_broadcasts(&broadcasts);
    assert_eq!(l.destination(&Address::v4(broadcasts[0])), Some(BROADCAST));
    assert_eq!(l.destination(&Address::v4(broadcasts[1])), Some(BROADCAST));
    assert_eq!(l.destination(&Address::v4(broadcasts[2])), None);

    let config = Config {
        addresses: 6,
        ..Config::DEFAULT
    };
    let mut l = Link::new(
        &config,
        heap(&config, None),
        Medium::Ethernet,
        OURS,
        super::link_sources(1),
        fictionet_layer_link::MTU,
    )
    .expect("configured layout");
    let broadcasts = core::array::from_fn::<_, 6, _>(|at| 0x0a00_00ff + (at as u32) * 256);
    l.set_ipv4_broadcasts(&broadcasts);
    for address in broadcasts {
        assert_eq!(l.destination(&Address::v4(address)), Some(BROADCAST));
    }
}

/// The link takes its arenas once and refuses any smaller than the layout
/// of its configuration; the ARP cache and the owed ring have at least one
/// place, the Default Router List at least two ("A host MUST retain at
/// least two router addresses", RFC 4861 section 6.3.4), and the Neighbor
/// Cache one more than that list.
#[test]
fn arenas_smaller_than_the_layout_are_refused() {
    let config = Config {
        addresses: 1,
        neighbours: 2,
        addresses6: 1,
        neighbours6: 2,
        routers6: 2,
        destinations6: fictionet_layer_link::nd::DESTS6,
        owed: 2,
        upward_notices: 2,
        ..Config::DEFAULT
    };
    let make = |a: Arenas<Heap>| {
        Link::new(
            &config,
            a,
            Medium::Ethernet,
            OURS,
            super::link_sources(1),
            fictionet_layer_link::MTU,
        )
        .is_some()
    };
    assert!(make(heap(&config, None)));
    for arena in 0..9 {
        assert!(!make(heap(&config, Some(arena))), "arena {arena} short");
    }
    let none = Config {
        addresses: 0,
        neighbours: 0,
        addresses6: 0,
        neighbours6: 0,
        routers6: 0,
        destinations6: fictionet_layer_link::nd::DESTS6,
        owed: 0,
        upward_notices: 0,
        ..Config::DEFAULT
    };
    let need = fictionet_layer_link::layout(&none);
    assert_eq!(
        (need.neighbours, need.neighbours6, need.routers6, need.owed),
        (1, 3, 2, 1)
    );
    let one = Config {
        routers6: 1,
        ..config
    };
    assert_eq!(fictionet_layer_link::layout(&one).routers6, 2);
    let mut arenas = heap(&config, None);
    arenas.routers6.truncate(1);
    assert!(
        Link::new(
            &one,
            arenas,
            Medium::Ethernet,
            OURS,
            super::link_sources(1),
            fictionet_layer_link::MTU,
        )
        .is_none(),
        "a one-place router list is refused"
    );
}

/// An ARP cache and owed ring of the places their arenas have: with two
/// places in each, two requests fill both, so a third is left unread while
/// the ring is full, and once drained its sender takes the place of the
/// least recently updated peer (call 6).
#[test]
fn the_cache_and_the_ring_are_the_arenas_sizes() {
    let config = Config {
        addresses: 1,
        neighbours: 2,
        addresses6: 1,
        neighbours6: 1,
        routers6: 1,
        destinations6: fictionet_layer_link::nd::DESTS6,
        owed: 2,
        upward_notices: 2,
        ..Config::DEFAULT
    };
    let mut l = Link::new(
        &config,
        heap(&config, None),
        Medium::Ethernet,
        OURS,
        super::link_sources(1),
        fictionet_layer_link::MTU,
    )
    .unwrap();
    assert_eq!(l.set_addresses(&[ME, 0x0a00_0009]), 1);
    let peers = [
        ([2, 0, 0, 0, 0, 2], 0x0a00_0002),
        ([2, 0, 0, 0, 0, 3], 0x0a00_0003),
        ([2, 0, 0, 0, 0, 4], 0x0a00_0004),
    ];
    for (i, (mac, ip)) in peers.iter().enumerate() {
        let req = padded(BROADCAST, *mac, 0x0806, &arp(1, *mac, *ip, [0; 6], ME));
        let _ = l.arrive(10 + i as u64, Wire { bytes: &req });
    }
    assert_eq!(l.neighbours_len(), 2);
    assert_eq!(l.lookup(peers[0].1, 20), Some(peers[0].0));
    assert_eq!(l.lookup(peers[1].1, 20), Some(peers[1].0));
    assert_eq!(l.lookup(peers[2].1, 20), None, "ring was full");
    assert_eq!(drain(&mut l, 20).len(), 2, "two places owed");
    let third = padded(
        BROADCAST,
        peers[2].0,
        0x0806,
        &arp(1, peers[2].0, peers[2].1, [0; 6], ME),
    );
    let _ = l.arrive(20, Wire { bytes: &third });
    assert_eq!(
        l.lookup(peers[0].1, 20),
        None,
        "the oldest peer's entry gave way"
    );
    assert_eq!(l.lookup(peers[1].1, 20), Some(peers[1].0));
    assert_eq!(l.lookup(peers[2].1, 20), Some(peers[2].0));
    assert_eq!(drain(&mut l, 20).len(), 1, "answered");
}

#[test]
fn a_frame_the_link_can_never_send_is_refused_with_sends_error() {
    let mut l = link();
    let mut big = hop(0xffff_ffff);
    big.bytes = 1501;
    assert!(
        matches!(l.header(&big), Sending::Never(SendRefusal::TooLarge(_))),
        "RFC 894: at most 1500 octets"
    );
    big.bytes = 1500;
    assert!(matches!(l.header(&big), Sending::Now(_)));
    l.addresses_len = 0;
    assert!(
        matches!(
            l.header(&hop(YOU)),
            Sending::Never(SendRefusal::LocalNetwork)
        ),
        "no IPv4 address to ask ARP from"
    );
    assert!(
        matches!(l.header(&hop(0xffff_ffff)), Sending::Now(_)),
        "broadcast needs no resolution"
    );
}

/// Whether `f` is an ARP request for `target`.
fn asks_for(f: &[u8], target: u32) -> bool {
    let p = &f[HEADER..];
    (u16::from_be_bytes([f[12], f[13]]) == 0x0806)
        && (u16::from_be_bytes([p[6], p[7]]) == 1)
        && (u32::from_be_bytes([p[24], p[25], p[26], p[27]]) == target)
}

/// Call 6: spoofed ARP requests naming us from ever new senders, arriving
/// all the time, never hold back a lookup of ours: the request for the
/// gateway goes at once, and no peer's packet takes the place of an
/// address this host resolved.
#[test]
fn peers_filling_the_cache_never_hold_back_our_own_request() {
    let mut l = link();
    let gateway = 0x0a00_00fe;
    let flood = |l: &mut Link<OwnedLink<Global>>, now: u64, n: u32| {
        let mut sent = Vec::new();
        for k in 0..2 * NEIGHBOURS as u32 {
            let i = n * 64 + k;
            let peer = [2, 0, 0, 3, (i >> 8) as u8, i as u8];
            let req = padded(
                BROADCAST,
                peer,
                0x0806,
                &arp(1, peer, 0x0a00_1000 + i, [0; 6], ME),
            );
            l.arrive(now, Wire { bytes: &req });
            sent.extend(drain(l, now));
        }
        sent
    };
    flood(&mut l, 10, 0);
    l.want(20, &hop(gateway));
    let mut sent = flood(&mut l, 20, 1);
    sent.extend(drain(&mut l, 20));
    let asked = sent.iter().filter(|f| asks_for(f, gateway)).count();
    assert_eq!(asked, 1, "the request goes at once");
    let reply = padded(OURS, PEER, 0x0806, &arp(2, PEER, gateway, OURS, ME));
    l.arrive(30, Wire { bytes: &reply });
    for n in 2..40 {
        flood(&mut l, 30 + u64::from(n) * 1000, n);
        assert_eq!(
            l.lookup(gateway, 30 + u64::from(n) * 1000),
            Some(PEER),
            "a resolved entry is never replaced by a peer's packet"
        );
        l.want(30 + u64::from(n) * 1000, &hop(gateway));
        let reply = padded(OURS, PEER, 0x0806, &arp(2, PEER, gateway, OURS, ME));
        l.arrive(30 + u64::from(n) * 1000, Wire { bytes: &reply });
    }
}

/// Call 6: with every place holding an address this host resolved, kept
/// fresh by its sender's broadcasts, a new lookup of ours takes the place
/// of the least recently updated one (Linux neigh_forced_gc), so the
/// gateway's request goes at once.
#[test]
fn our_own_lookup_takes_our_least_recently_updated_place() {
    let mut l = link();
    for i in 0..NEIGHBOURS as u32 {
        l.want(0, &hop(YOU + i));
    }
    drain(&mut l, 0);
    for i in 0..NEIGHBOURS as u32 {
        let peer = [2, 0, 0, 0, 1, i as u8];
        let reply = padded(OURS, peer, 0x0806, &arp(2, peer, YOU + i, OURS, ME));
        l.arrive(10 + u64::from(i), Wire { bytes: &reply });
    }
    let gateway = 0x0a00_00fe;
    let now = 5_000;
    for i in 1..NEIGHBOURS as u32 {
        let peer = [2, 0, 0, 0, 1, i as u8];
        let refresh = padded(
            BROADCAST,
            peer,
            0x0806,
            &arp(1, peer, YOU + i, [0; 6], 0x0a00_0009),
        );
        l.arrive(now, Wire { bytes: &refresh });
    }
    l.want(now, &hop(gateway));
    let sent = drain(&mut l, now);
    assert!(
        sent.iter().any(|f| asks_for(f, gateway)),
        "the gateway's request goes at once"
    );
    assert_eq!(
        l.lookup(YOU, now),
        None,
        "the least recently updated gave way"
    );
    for i in 1..NEIGHBOURS as u32 {
        assert!(l.lookup(YOU + i, now).is_some());
    }
}

/// Call 8 (rfc/link DEVIATIONS.md, Adds a limit): an ARP packet whose
/// sender hardware address is the broadcast, zero, a group address or this
/// link's own is neither learned nor answered: no neighbour is reached at
/// such an address (RFC 1812 section 3.3.2 for group addresses; Linux
/// `arp_rcv` drops ARP from its own address).
#[test]
fn an_arp_sender_with_no_individual_or_with_our_address_is_not_learned() {
    for bad in [BROADCAST, [0; 6], [1, 0, 0x5e, 0, 0, 1], OURS] {
        let mut l = link();
        let req = padded(BROADCAST, PEER, 0x0806, &arp(1, bad, YOU, [0; 6], ME));
        let _ = l.arrive(5, Wire { bytes: &req });
        assert_eq!(l.lookup(YOU, 5), None, "{bad:?} learned");
        assert!(drain(&mut l, 5).is_empty(), "{bad:?} answered");
    }
}

/// Within a second of its last change a held link address is not replaced
/// by another (call 7, Linux `neigh/default/locktime`).
#[test]
fn within_a_second_a_learned_link_address_is_not_replaced() {
    let mut l = link();
    let reply = padded(OURS, PEER, 0x0806, &arp(2, PEER, YOU, OURS, ME));
    let _ = l.arrive(0, Wire { bytes: &reply });
    let other = [2, 0, 0, 0, 0, 7];
    let late = padded(OURS, other, 0x0806, &arp(2, other, YOU, OURS, ME));
    let _ = l.arrive(999, Wire { bytes: &late });
    assert_eq!(l.lookup(YOU, 999), Some(PEER));
    let _ = l.arrive(1_000, Wire { bytes: &late });
    assert_eq!(l.lookup(YOU, 1_000), Some(other));
}

/// The ARP packets of one neighbour, each with its time, operation and link
/// address, all to this host, and the link address held after them.
#[track_caller]
fn after_arp(packets: &[(u64, u16, [u8; 6])], held: [u8; 6]) {
    let mut l = link();
    for &(at, op, mac) in packets {
        let packet = padded(OURS, mac, 0x0806, &arp(op, mac, YOU, OURS, ME));
        let _ = l.arrive(at, Wire { bytes: &packet });
        let _ = drain(&mut l, at);
    }
    let last = packets[packets.len() - 1].0;
    assert_eq!(l.lookup(YOU, last), Some(held));
}

const MOVED: [u8; 6] = [2, 0, 0, 0, 0, 7];

/// A packet that changes nothing does not start the second again, as in Linux
/// (`__neigh_update`): a neighbour that is heard all the time can move.
#[test]
fn a_repeated_pair_does_not_start_the_second_again() {
    after_arp(&[(0, 2, PEER), (900, 2, PEER), (1_000, 2, MOVED)], MOVED);
    after_arp(&[(0, 2, PEER), (900, 1, PEER), (1_000, 2, MOVED)], MOVED);
    after_arp(&[(0, 1, PEER), (900, 1, PEER), (1_000, 2, MOVED)], MOVED);
}

/// The first reply that confirms a pair learned from a request does.
#[test]
fn the_reply_that_confirms_a_pair_starts_the_second_again() {
    after_arp(&[(0, 1, PEER), (900, 2, PEER), (1_899, 2, MOVED)], PEER);
    after_arp(&[(0, 1, PEER), (900, 2, PEER), (1_900, 2, MOVED)], MOVED);
    after_arp(
        &[
            (0, 2, PEER),
            (1_500, 1, MOVED),
            (2_300, 2, MOVED),
            (3_299, 2, PEER),
        ],
        MOVED,
    );
}

/// The pair of a request for this host's address is taken at once, as in Linux
/// (`neigh_event_ns`); that of a request for another's waits out the second.
#[test]
fn a_request_for_this_host_is_not_locked_out() {
    after_arp(&[(0, 2, PEER), (1, 1, MOVED)], MOVED);
    let mut l = link();
    let reply = padded(OURS, PEER, 0x0806, &arp(2, PEER, YOU, OURS, ME));
    let _ = l.arrive(0, Wire { bytes: &reply });
    let other = padded(
        BROADCAST,
        MOVED,
        0x0806,
        &arp(1, MOVED, YOU, [0; 6], YOU + 9),
    );
    let _ = l.arrive(999, Wire { bytes: &other });
    assert_eq!(l.lookup(YOU, 999), Some(PEER));
}

/// A reply to the sender's own address is an announcement only when its two
/// link addresses are equal too, as in Linux (`arp_is_garp`).
#[test]
fn a_reply_to_the_sender_at_another_link_address_is_no_announcement() {
    let mut l = link();
    let reply = padded(OURS, PEER, 0x0806, &arp(2, PEER, YOU, OURS, ME));
    let _ = l.arrive(0, Wire { bytes: &reply });
    let own = padded(OURS, MOVED, 0x0806, &arp(2, MOVED, YOU, OURS, YOU));
    let _ = l.arrive(999, Wire { bytes: &own });
    assert_eq!(l.lookup(YOU, 999), Some(PEER));
    let _ = l.arrive(1_000, Wire { bytes: &own });
    assert_eq!(l.lookup(YOU, 1_000), Some(MOVED));
}

/// A pair heard again is kept for the whole timeout from then on, also when
/// the packet changes nothing (RFC 1122 section 2.3.2.1).
#[test]
fn a_repeated_pair_starts_the_timeout_again() {
    let mut l = link();
    let reply = padded(OURS, PEER, 0x0806, &arp(2, PEER, YOU, OURS, ME));
    for at in [0, 30_000] {
        let _ = l.arrive(at, Wire { bytes: &reply });
    }
    assert_eq!(l.lookup(YOU, 30_000 + KEEP_MS - 1), Some(PEER));
    assert_eq!(l.lookup(YOU, 30_000 + KEEP_MS), None);
}

/// A pair the program gives replaces a held one at once, as in Linux
/// (`neigh_add` with a replace: `NEIGH_UPDATE_F_OVERRIDE`).
#[test]
fn a_pair_the_program_gives_is_not_locked_out() {
    for held in [Heard::Told, Heard::Answer, Heard::Aside] {
        let mut l = link();
        l.learn(YOU, PEER, 0, Insert::Yes, held);
        assert!(l.learn(YOU, MOVED, 1, Insert::Yes, Heard::Told));
        assert_eq!(l.lookup(YOU, 1), Some(MOVED));
        // The new pair is held for a second of its own.
        l.learn(YOU, PEER, 1_000, Insert::Yes, Heard::Answer);
        assert_eq!(l.lookup(YOU, 1_000), Some(MOVED));
        l.learn(YOU, PEER, 1_001, Insert::Yes, Heard::Answer);
        assert_eq!(l.lookup(YOU, 1_001), Some(PEER));
    }
}

/// A pair the program gives again changes nothing and does not start the second
/// again, unless it is the first to confirm the pair (Linux `__neigh_update`).
#[test]
fn a_pair_the_program_repeats_does_not_start_the_second_again() {
    for (first, held) in [(Heard::Told, MOVED), (Heard::Aside, PEER)] {
        let mut l = link();
        l.learn(YOU, PEER, 0, Insert::Yes, first);
        l.learn(YOU, PEER, 900, Insert::Yes, Heard::Told);
        l.learn(YOU, MOVED, 1_000, Insert::Yes, Heard::Answer);
        assert_eq!(l.lookup(YOU, 1_000), Some(held));
    }
}

/// A gratuitous ARP announcement (sender protocol address equal to target
/// protocol address; of a reply the link addresses too) replaces a held
/// neighbour's link address at once, even within the lock time, as Linux does
/// for failover announcements (call 7). One for an address not in the cache is
/// not added.
#[test]
fn a_gratuitous_arp_replaces_a_learned_link_address_within_a_second() {
    let other = [2, 0, 0, 0, 0, 7];
    for (op, target) in [(1, [0; 6]), (2, other)] {
        let mut l = link();
        let reply = padded(OURS, PEER, 0x0806, &arp(2, PEER, YOU, OURS, ME));
        let _ = l.arrive(0, Wire { bytes: &reply });
        assert_eq!(l.lookup(YOU, 0), Some(PEER));
        let garp = padded(BROADCAST, other, 0x0806, &arp(op, other, YOU, target, YOU));
        let _ = l.arrive(500, Wire { bytes: &garp });
        assert_eq!(
            l.lookup(YOU, 500),
            Some(other),
            "op {op}: replaced within a second"
        );
        assert!(drain(&mut l, 500).is_empty(), "op {op}: not answered");
        let unknown = YOU + 1;
        let garp_unknown = padded(
            BROADCAST,
            other,
            0x0806,
            &arp(op, other, unknown, target, unknown),
        );
        let _ = l.arrive(
            500,
            Wire {
                bytes: &garp_unknown,
            },
        );
        assert_eq!(l.lookup(unknown, 500), None, "op {op}: unknown not added");
    }
}

/// The sender hardware address test comes before the merge: a gratuitous
/// ARP from a group, zero or this link's own address replaces nothing.
#[test]
fn a_gratuitous_arp_with_a_bad_sender_hardware_address_is_still_ignored() {
    for bad in [BROADCAST, [0; 6], [1, 0, 0x5e, 0, 0, 1], OURS] {
        for op in [1u16, 2u16] {
            let mut l = link();
            let reply = padded(OURS, PEER, 0x0806, &arp(2, PEER, YOU, OURS, ME));
            let _ = l.arrive(0, Wire { bytes: &reply });
            let garp = padded(BROADCAST, PEER, 0x0806, &arp(op, bad, YOU, [0; 6], YOU));
            let _ = l.arrive(10, Wire { bytes: &garp });
            assert_eq!(
                l.lookup(YOU, 10),
                Some(PEER),
                "op {op}, sender {bad:?}: replaced"
            );
            assert!(
                drain(&mut l, 10).is_empty(),
                "op {op}, sender {bad:?}: answered"
            );
        }
    }
}

/// An announcement of a multicast or broadcast protocol address changes
/// nothing, even for one whose pair was held before it became a broadcast
/// address (Linux `arp_is_garp` wants a unicast address too).
#[test]
fn a_gratuitous_arp_for_a_group_or_broadcast_address_is_ignored() {
    let other = [2, 0, 0, 0, 0, 7];
    let broadcast = 0x0a00_0003;
    for address in [0xe000_0005, u32::MAX, broadcast] {
        for (op, target) in [(1, [0; 6]), (2, other)] {
            let mut l = link();
            let _ = l.learn(address, PEER, 0, Insert::Yes, Heard::Told);
            l.set_ipv4_broadcasts(&[broadcast]);
            let garp = padded(
                BROADCAST,
                other,
                0x0806,
                &arp(op, other, address, target, address),
            );
            let _ = l.arrive(500, Wire { bytes: &garp });
            l.set_ipv4_broadcasts(&[]);
            assert_eq!(l.lookup(address, 500), None, "op {op}, {address:#x}");
        }
    }
}

#[test]
fn a_zero_hold_time_is_refused() {
    let config = Config {
        unreachable_ms: 0,
        ..Config::DEFAULT
    };
    assert!(
        Link::new(
            &config,
            heap(&config, None),
            Medium::Ethernet,
            OURS,
            super::link_sources(1),
            fictionet_layer_link::MTU,
        )
        .is_none()
    );
}

#[test]
fn a_failed_arp_entry_honors_the_configured_hold_time() {
    let config = Config {
        neighbours: 1,
        unreachable_ms: 137,
        ..Config::DEFAULT
    };
    let mut link = Link::new(
        &config,
        heap(&config, None),
        Medium::Ethernet,
        OURS,
        super::link_sources(1),
        fictionet_layer_link::MTU,
    )
    .unwrap();
    assert_eq!(link.set_addresses(&[ME]), 1);

    let start = 10;
    link.want(start, &hop(YOU));
    for step in 0..3 {
        assert_eq!(drain(&mut link, start + step * RETRY_MS).len(), 1);
    }
    let failed = start + 3 * RETRY_MS;
    let expires = failed + config.unreachable_ms;
    assert_eq!(link.freed_at(), failed);
    assert!(drain(&mut link, failed).is_empty());
    assert_eq!(link.free_place(failed), 0, "free at once");
    assert_eq!(link.neighbours()[0].failed.until, expires);
    assert!(matches!(
        link.pull(failed),
        Pulled::Up(ToIp::Unreachable(_))
    ));
    link.want(expires - 1, &hop(YOU));
    assert!(drain(&mut link, expires - 1).is_empty(), "still refused");
    link.want(expires, &hop(YOU));
    assert_eq!(drain(&mut link, expires).len(), 1);
}

/// One place and a hold longer than a lookup takes: the failure of the next
/// lookup there is told when the hold of the last ends, so no hold is cut
/// short, and `wake` names that time.
#[test]
fn a_failure_waits_for_the_hold_of_the_last_one_in_its_place() {
    let config = Config {
        neighbours: 1,
        unreachable_ms: 10_000,
        ..Config::DEFAULT
    };
    let mut link = Link::new(
        &config,
        heap(&config, None),
        Medium::Ethernet,
        OURS,
        super::link_sources(1),
        fictionet_layer_link::MTU,
    )
    .unwrap();
    assert_eq!(link.set_addresses(&[ME]), 1);
    let other = YOU + 1;
    let ends = 3000 + config.unreachable_ms;
    for (start, who) in [(0, YOU), (3000, other)] {
        link.want(start, &hop(who));
        for step in 0..3 {
            assert_eq!(drain(&mut link, start + step * RETRY_MS).len(), 1);
        }
        assert!(drain(&mut link, start + 3 * RETRY_MS).is_empty());
        while !matches!(link.pull(start + 3 * RETRY_MS), Pulled::Nothing) {}
    }
    assert!(link.resolution_failed(Address::v4(YOU)));
    assert!(!link.resolution_failed(Address::v4(other)));
    assert!(link.resolving(Address::v4(other)));
    assert_eq!(link.freed_at(), ends);
    assert_eq!(link.wake(), ends);
    assert!(drain(&mut link, ends).is_empty());
    assert!(!link.resolution_failed(Address::v4(YOU)));
    assert!(link.resolution_failed(Address::v4(other)));
}

/// The hold a failure waits for ends early when that address's pair is
/// learned, so the failure is due then, and `wake` says so.
#[test]
fn a_learned_pair_lets_the_failure_that_waited_for_its_hold_be_told() {
    let config = Config {
        neighbours: 2,
        unreachable_ms: 10_000,
        ..Config::DEFAULT
    };
    let mut link = Link::new(
        &config,
        heap(&config, None),
        Medium::Ethernet,
        OURS,
        super::link_sources(1),
        fictionet_layer_link::MTU,
    )
    .unwrap();
    assert_eq!(link.set_addresses(&[ME]), 1);
    let other = YOU + 1;
    for (start, who) in [(0, YOU), (3000, other)] {
        link.want(start, &hop(who));
        for step in 0..=3 {
            drain(&mut link, start + step * RETRY_MS);
        }
        while !matches!(link.pull(start + 3 * RETRY_MS), Pulled::Nothing) {}
    }
    assert_eq!(link.wake(), 3000 + config.unreachable_ms);
    let now = 7000;
    assert!(!link.learn(YOU, PEER, now, Insert::Yes, Heard::Told));
    assert!(link.wake() <= now, "due at {}", link.wake());
    assert!(drain(&mut link, now).is_empty());
    assert!(link.resolution_failed(Address::v4(other)));
}

/// A packet ends the hold after a failed lookup of its sender, also when a
/// full table has no place for the pair.
#[test]
fn a_packet_ends_the_hold_of_its_sender_with_no_place_for_the_pair() {
    let config = Config {
        neighbours: 1,
        ..Config::DEFAULT
    };
    let mut link = Link::new(
        &config,
        heap(&config, None),
        Medium::Ethernet,
        OURS,
        super::link_sources(1),
        fictionet_layer_link::MTU,
    )
    .unwrap();
    assert_eq!(link.set_addresses(&[ME]), 1);
    link.want(0, &hop(YOU));
    for step in 0..=3 {
        drain(&mut link, step * RETRY_MS);
    }
    let now = 3 * RETRY_MS;
    link.want(now, &hop(YOU + 1));
    assert_eq!(drain(&mut link, now).len(), 1);
    assert!(link.resolution_failed(Address::v4(YOU)));
    let request = padded(BROADCAST, PEER, 0x0806, &arp(1, PEER, YOU, [0; 6], ME));
    link.arrive(now, Wire { bytes: &request });
    assert_eq!(link.lookup(YOU, now), None);
    assert!(!link.resolution_failed(Address::v4(YOU)));
}

fn failed_arp_link() -> (Link<OwnedLink<Global>>, usize, u64) {
    let mut link = link();
    let start = 10;
    link.want(start, &hop(YOU));
    let slot = link.place_of(YOU);
    for step in 0..3 {
        assert_eq!(drain(&mut link, start + step * RETRY_MS).len(), 1);
    }
    let failed = start + 3 * RETRY_MS;
    assert!(drain(&mut link, failed).is_empty());
    assert!(link.resolution_failed(Address::v4(YOU)));
    (link, slot, failed)
}

#[test]
fn teaching_a_neighbour_reuses_its_failed_arp_slot() {
    let (mut link, slot, failed) = failed_arp_link();
    let _ = link.learn(YOU, PEER, failed, Insert::Yes, Heard::Told);
    assert_eq!(link.place_of(YOU), slot);
    assert!(!link.resolution_failed(Address::v4(YOU)));
    assert_eq!(link.lookup(YOU, failed), Some(PEER));
}

#[test]
fn an_arp_packet_reuses_its_failed_arp_slot() {
    let (mut link, slot, failed) = failed_arp_link();
    let request = padded(BROADCAST, PEER, 0x0806, &arp(1, PEER, YOU, [0; 6], ME));
    assert!(matches!(
        link.arrive(failed, Wire { bytes: &request }),
        Arrival::Done
    ));
    assert_eq!(link.place_of(YOU), slot);
    assert!(!link.resolution_failed(Address::v4(YOU)));
    assert_eq!(link.lookup(YOU, failed), Some(PEER));
}

#[test]
fn the_ipv6_destination_cache_uses_its_configured_capacity() {
    for capacity in [12, 0] {
        let config = Config {
            destinations6: capacity,
            ..Config::DEFAULT
        };
        let mut link = Link::new(
            &config,
            heap(&config, None),
            Medium::Ethernet,
            OURS,
            super::link_sources(1),
            fictionet_layer_link::MTU,
        )
        .unwrap();
        let destination = 0x2001_0db8_0000_0000_0000_0000_0000_0001;
        let hop = 0xfe80_0000_0000_0000_0000_0000_0000_0002;
        for offset in 0..capacity.max(1) {
            link.nd.set_dest(destination + offset as u128, hop);
        }
        for offset in 0..capacity {
            assert_eq!(link.nd.first_hop(destination + offset as u128), Some(hop));
        }
        link.nd.set_dest(destination + capacity as u128, hop);
        assert_eq!(link.nd.first_hop(destination), None);
        if capacity != 0 {
            assert_eq!(link.nd.first_hop(destination + capacity as u128), Some(hop));
            link.nd.drop_router(hop);
            assert_eq!(link.nd.first_hop(destination + capacity as u128), None);
        }
    }
}

/// A frame the layer below answers "later" for (`deferred`) is not offered
/// again at the same time, and the link does not ask to be polled again at
/// that time; once time moves, it is offered again.
#[test]
fn a_frame_the_layer_below_defers_waits_until_time_moves() {
    let mut l = link();
    l.want(10, &hop(YOU));
    assert!(l.prepare(10).is_some(), "the ARP request is owed");
    l.deferred(10);
    assert!(l.prepare(10).is_none());
    assert_eq!(l.wake(), 11, "polled again at the next time");
    assert!(l.prepare(11).is_some(), "offered again once time moves");
}

/// Two hosts that do not answer fail at once, and IP takes one failure of the
/// two. The other one's is that of the packets that waited till then, so a new
/// lookup of its address starts only once IP has taken it.
#[test]
fn no_arp_lookup_starts_while_ip_is_owed_the_failure_of_the_last_one() {
    let mut l = link();
    let hold = Config::DEFAULT.unreachable_ms;
    let other = YOU + 1;
    for at in [0, 1000, 2000] {
        l.want(at, &hop(YOU));
        l.want(at, &hop(other));
        assert_eq!(drain(&mut l, at).len(), 2, "both asked at {at}");
    }
    let told = |l: &mut Link<OwnedLink<Global>>, now| match l.pull(now) {
        Pulled::Up(ToIp::Unreachable(failed)) => Some(failed.next_hop),
        _ => None,
    };
    assert_eq!(told(&mut l, 3000), Some(Address::v4(YOU)));

    let later = 3000 + hold;
    l.want(later, &hop(other));
    assert!(!l.resolving(Address::v4(other)), "its failure is owed");
    assert_eq!(told(&mut l, later), Some(Address::v4(other)));
    l.want(later, &hop(other));
    assert!(l.resolving(Address::v4(other)), "a new one");
    assert_eq!(told(&mut l, later), None);
    assert_eq!(drain(&mut l, later).len(), 1, "it asks");
}

/// A lookup that has had its three ARP requests and its last second is over
/// even before IP pulls the failure: `want` ends it instead of letting a new
/// packet join it.
#[test]
fn want_ends_an_arp_lookup_whose_time_is_over() {
    let mut l = link();
    for at in [0, 1000, 2000] {
        l.want(at, &hop(YOU));
        assert_eq!(drain(&mut l, at).len(), 1, "asked at {at}");
    }
    l.want(3000, &hop(YOU));
    assert!(
        !l.resolving(Address::v4(YOU)),
        "the lookup is already over at 3000"
    );
    assert!(
        l.resolution_failed(Address::v4(YOU)),
        "its failure is now owed"
    );
}
