//! Integration tests for dynamic multicast (RFC 2236 IGMPv2 / RFC 3810 MLDv2),
//! RFC 6864 atomic `DF=1/ID=0`, RFC 1122 Redirect & `GET_MAXSIZES`, and
//! `Ip::build` configuration validation.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_codec::checksum::internet;
use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Layer, Takes};
use fictionet_interface_datagrams::{DfMode, IpSend, Leading, Up, Upward};
use fictionet_interface_packets::{IpInput, LinkCast, ToIp};
use fictionet_layer_ip::{
    Arenas, Cidr4, Cidr6, Config, FREE, GroupReport, Ip, Limits, Memory, Message, NO_CIDR4,
    NO_CIDR6, NO_MESSAGE, NO_ROUTE4, NO_ROUTE6, Route4, Route6, Slot, igmp, layout, mld,
};
use fictionet_proto_ip::ip::Direction;
use fictionet_proto_ip::{ipv4, ipv6};

struct Heap;

impl Memory for Heap {
    type Addresses4 = Vec<Cidr4>;
    type Addresses6 = Vec<Cidr6>;
    type Routes4 = Vec<Route4>;
    type Routes6 = Vec<Route6>;
    type Slots = Vec<Slot>;
    type Reassembly = Vec<u8>;
    type Messages = Vec<Message>;
    type MessageBytes = Vec<u8>;
    type PathMtu4 = Vec<fictionet_layer_ip::PathMtu4>;
    type PathMtu6 = Vec<fictionet_layer_ip::Pmtu6>;
}

fn heap(limits: &Limits) -> Arenas<Heap> {
    let need = layout(limits);
    Arenas {
        addresses4: vec![NO_CIDR4; need.addresses4],
        addresses6: vec![NO_CIDR6; need.addresses6],
        routes4: vec![NO_ROUTE4; need.routes4],
        routes6: vec![NO_ROUTE6; need.routes6],
        slots: vec![FREE; need.slots],
        reassembly: vec![0; need.reassembly_bytes],
        messages: vec![NO_MESSAGE; need.messages],
        message_bytes: vec![0; need.messages_bytes],
        path_mtu4: vec![fictionet_layer_ip::NO_PMTU4; need.path_mtu_entries.0],
        path_mtu6: vec![fictionet_layer_ip::NO_PMTU6; need.path_mtu_entries.1],
    }
}

const ME4: u32 = 0x0a00_0002;
const GW4: u32 = 0x0a00_0001;
const PEER4: u32 = 0x0a00_0003;
const ME6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0002;
const PEER6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0003;

fn build_dual_stack() -> Ip<Heap> {
    let limits = Limits::new(1504);
    let mut cfg = Config::new(1500);
    cfg.gateway4 = GW4;
    Ip::build(
        cfg,
        &limits,
        heap(&limits),
        &[Cidr4 {
            address: ME4,
            prefix: 24,
        }],
        &[Cidr6 {
            address: ME6,
            prefix: 64,
        }],
        &[0xe000_00fb],
        &[0xff02_0000_0000_0000_0000_0000_0000_00fb],
    )
    .expect("dual-stack MTU 1500 with multicast must build")
}

#[test]
fn build_validates_dual_stack_v4_only_v6_only_and_rejects_bad() {
    let l1500 = Limits::new(1504);
    let ip = build_dual_stack();
    // MMS_R is the 1504 data octets a slot reassembles (RFC 1122 3.3.2).
    assert_eq!(ip.max_sizes4(0, (ME4, PEER4, 0)), (1504, 1480));
    assert!(ip.host.has_group4(0xe000_00fb));
    assert!(
        ip.host
            .has_group6(0xff02_0000_0000_0000_0000_0000_0000_00fb)
    );

    // IPv4-only at MTU 576 succeeds.
    let l576 = Limits::new(576);
    let v4_only = Ip::build(
        Config::new(576),
        &l576,
        heap(&l576),
        &[Cidr4 {
            address: ME4,
            prefix: 24,
        }],
        &[],
        &[],
        &[],
    )
    .expect("IPv4-only MTU 576 must build");
    assert_eq!(v4_only.max_sizes4(0, (ME4, PEER4, 0)), (576, 556));

    // IPv6-only at MTU 1280 succeeds.
    let l1280 = Limits::new(1504);
    assert!(
        Ip::build(
            Config::new(1280),
            &l1280,
            heap(&l1280),
            &[],
            &[Cidr6 {
                address: ME6,
                prefix: 64,
            }],
            &[],
            &[],
        )
        .is_some()
    );

    // IPv6 with MTU < 1280 is rejected.
    assert!(
        Ip::build(
            Config::new(576),
            &l576,
            heap(&l576),
            &[],
            &[Cidr6 {
                address: ME6,
                prefix: 64,
            }],
            &[],
            &[],
        )
        .is_none()
    );

    // Zero hop limit or zero reassembly timeout or any_ip is rejected.
    let mut bad = Config::new(1500);
    bad.hop_limit = 0;
    assert!(Ip::build(bad, &l1500, heap(&l1500), &[], &[], &[], &[]).is_none());
    let mut bad2 = Config::new(1500);
    bad2.reassembly_timeout_ms = 0;
    assert!(Ip::build(bad2, &l1500, heap(&l1500), &[], &[], &[], &[]).is_none());
    let mut bad3 = Config::new(1500);
    bad3.any_ip = true;
    assert!(Ip::build(bad3, &l1500, heap(&l1500), &[], &[], &[], &[]).is_none());
}

#[test]
fn dynamic_multicast4_rx_and_igmpv2_reports() {
    let mut ip = build_dual_stack();
    let group: u32 = 0xefff_0102;
    assert!(!ip.host.join_group4(0xe000_0001)); // 224.0.0.1 is permanent, never dynamically joined

    // Packet to unjoined group is dropped.
    let mut pkt = [0u8; 28];
    let hdr = ipv4::Outgoing {
        tos: 0,
        identification: 0,
        dont_fragment: true,
        ttl: 1,
        protocol: 17,
        source: PEER4,
        destination: group,
    };
    assert!(ipv4::write(&mut pkt, &hdr));
    assert!(matches!(
        ip.arrive(
            0,
            ToIp::Packet(IpInput::Ipv4 {
                bytes: &pkt,
                link: LinkCast::Multicast,
            })
        ),
        Arrival::Done
    ));

    // Join and verify RX acceptance.
    assert!(ip.host.join_group4(group));
    assert!(matches!(
        ip.arrive(
            0,
            ToIp::Packet(IpInput::Ipv4 {
                bytes: &pkt,
                link: LinkCast::Multicast,
            })
        ),
        Arrival::Up(Up::Upward(Upward::Transport { protocol: 17, .. }))
    ));

    // Emit IGMPv2 Membership Report and verify wire format.
    ip.host.reports.add(GroupReport::Join4(group));
    let hd = ip.prepare(10).expect("IGMPv2 report queued");
    let mut out = vec![0u8; hd.len];
    ip.emit(10, &mut out);
    assert_eq!(out[20..24], [0x94, 4, 0, 0], "RFC 2113 Router Alert");
    let ip_hdr = ipv4::decode(&out, Direction::Deliver).expect("valid IPv4 + Router Alert");
    assert_eq!(ip_hdr.header_len, 24);
    assert_eq!(ip_hdr.protocol, 2);
    assert_eq!(ip_hdr.ttl, 1);
    assert_eq!(ip_hdr.destination, group);
    let igmp_msg = igmp::decode(&out[ip_hdr.header_len..ip_hdr.total_len]).expect("valid IGMPv2");
    assert_eq!(igmp_msg.kind, igmp::Kind::V2Report);
    assert_eq!(igmp_msg.group, group);

    // Leave and verify Leave Group packet (to 224.0.0.2) and subsequent RX drop.
    assert!(ip.host.leave_group4(group));
    ip.host.reports.add(GroupReport::Leave4(group));
    let hd = ip.prepare(20).expect("IGMPv2 leave queued");
    let mut out = vec![0u8; hd.len];
    ip.emit(20, &mut out);
    assert_eq!(out[20..24], [0x94, 4, 0, 0], "RFC 2113 Router Alert");
    let ip_hdr = ipv4::decode(&out, Direction::Deliver).expect("valid IPv4 leave");
    assert_eq!(ip_hdr.destination, 0xe000_0002);
    let igmp_msg = igmp::decode(&out[ip_hdr.header_len..ip_hdr.total_len]).expect("valid IGMPv2");
    assert_eq!(igmp_msg.kind, igmp::Kind::Leave);
    assert_eq!(igmp_msg.group, group);

    assert!(matches!(
        ip.arrive(
            30,
            ToIp::Packet(IpInput::Ipv4 {
                bytes: &pkt,
                link: LinkCast::Multicast,
            })
        ),
        Arrival::Done
    ));
}

#[test]
fn dynamic_multicast6_rx_and_mldv2_report() {
    let mut ip = build_dual_stack();
    let group: u128 = 0xff05_0000_0000_0000_0000_0000_0000_1234;
    assert!(
        !ip.host
            .join_group6(0xff02_0000_0000_0000_0000_0000_0000_0001)
    ); // ff02::1 forbidden
    assert!(
        !ip.host
            .join_group6(0xff01_0000_0000_0000_0000_0000_0000_0002)
    ); // scope 1 forbidden

    let mut pkt = [0u8; 48];
    let hdr = ipv6::Outgoing {
        traffic_class: 0,
        flow_label: 0,
        next_header: 17,
        hop_limit: 1,
        source: PEER6,
        destination: group,
    };
    assert!(ipv6::write(&mut pkt, &hdr));
    assert!(matches!(
        ip.arrive(
            0,
            ToIp::Packet(IpInput::Ipv6 {
                bytes: &pkt,
                multicast: true,
            })
        ),
        Arrival::Done
    ));

    assert!(ip.host.join_group6(group));
    assert!(matches!(
        ip.arrive(
            0,
            ToIp::Packet(IpInput::Ipv6 {
                bytes: &pkt,
                multicast: true,
            })
        ),
        Arrival::Up(Up::Upward(Upward::Transport { protocol: 17, .. }))
    ));

    ip.host.reports.add(GroupReport::Join6(group));
    let hd = ip.prepare(10).expect("MLDv2 report queued");
    let mut out = vec![0u8; hd.len];
    ip.emit(10, &mut out);
    let dec = ipv6::decode::<ipv6::Receiver>(&out).expect("valid IPv6 MLDv2 packet");
    assert_eq!(dec.destination, mld::ALL_MLDV2_ROUTERS);
    assert_eq!(out[6], 0, "Next Header: Hop-by-Hop Options");
    assert_eq!(
        out[40..48],
        [58, 0, 5, 2, 0, 0, 1, 0],
        "RFC 2711 Router Alert of MLD"
    );
    let rec = mld::decode_v2_report_single(dec.source, dec.destination, &out[48..])
        .expect("valid MLDv2 report");
    assert_eq!(rec.record_type, mld::RecordType::ChangeToExclude);
    assert_eq!(rec.multicast_address, group);
}

#[test]
fn rfc6864_atomic_wrap_uses_df1_id0() {
    let mut ip = build_dual_stack();
    let req = IpSend {
        source: Address::v4(ME4),
        destination: Address::v4(PEER4),
        protocol: 17,
        tos: 0,
        hop_limit: None,
        df_mode: DfMode::Do,
        options: Leading::NONE,
        payload: 12,
        receiver_limit: None,
        initializing: false,
    };
    let mut buf1 = [0u8; 32];
    let mut buf2 = [0u8; 32];
    ip.wrap(1, &req, &mut buf1);
    ip.wrap(2, &req, &mut buf2);
    let h1 = ipv4::decode(&buf1, Direction::Deliver).expect("valid v4");
    let h2 = ipv4::decode(&buf2, Direction::Deliver).expect("valid v4");
    assert!(h1.dont_fragment);
    assert_eq!(h1.identification, 0);
    assert!(h2.dont_fragment);
    assert_eq!(h2.identification, 0);
}

/// An ICMPv4 Redirect (type 5, code 1) from the current gateway `GW4`,
/// naming `new_gw` for datagrams from `ME4` to `remote`.
fn redirect4(remote: u32, new_gw: u32) -> [u8; 56] {
    redirect4_quoting(ME4, remote, new_gw)
}

/// An ICMPv4 Redirect from the current gateway `GW4`, naming `new_gw` and
/// quoting a datagram from `source` to `remote`.
fn redirect4_quoting(source: u32, remote: u32, new_gw: u32) -> [u8; 56] {
    let mut quoted = [0u8; 28];
    let qh = ipv4::Outgoing {
        tos: 0,
        identification: 0,
        dont_fragment: true,
        ttl: 64,
        protocol: 17,
        source,
        destination: remote,
    };
    assert!(ipv4::write(&mut quoted, &qh));

    let mut pkt = [0u8; 20 + 8 + 28];
    pkt[20] = 5; // Redirect
    pkt[21] = 1; // Redirect Datagram for the Host
    pkt[24..28].copy_from_slice(&new_gw.to_be_bytes());
    pkt[28..56].copy_from_slice(&quoted);
    let csum = internet(&pkt[20..]);
    pkt[22..24].copy_from_slice(&csum.to_be_bytes());
    let outer = ipv4::Outgoing {
        tos: 0,
        identification: 0,
        dont_fragment: true,
        ttl: 64,
        protocol: 1,
        source: GW4,
        destination: ME4,
    };
    assert!(ipv4::write(&mut pkt, &outer));
    pkt
}

#[test]
fn rfc1122_redirect_updates_next_hop() {
    let mut ip = build_dual_stack();
    let remote: u32 = 0xcb00_710a; // 203.0.113.10 (off-link -> goes via GW4)
    let new_gw: u32 = 0x0a00_00fe; // 10.0.0.254 (on-link)
    assert_eq!(ip.host.next_hop4_for_at(ME4, remote, 0, 0), Some(GW4));
    let pkt = redirect4(remote, new_gw);
    assert!(matches!(
        ip.arrive(
            100,
            ToIp::Packet(IpInput::Ipv4 {
                bytes: &pkt,
                link: LinkCast::Unicast,
            })
        ),
        Arrival::Done
    ));
    assert_eq!(ip.host.next_hop4_for_at(ME4, remote, 0, 100), Some(new_gw));
}

/// RFC 1122 3.3.6: "When a host sends a datagram to a link-layer broadcast
/// address, the IP destination address MUST be a legal IP broadcast or IP
/// multicast address." A Redirect naming the directed broadcast of the
/// host's network as the gateway would send unicast datagrams to the
/// link-layer broadcast address; it is dropped.
#[test]
fn rfc1122_redirect_to_a_broadcast_gateway_is_dropped() {
    let mut ip = build_dual_stack();
    let remote: u32 = 0xcb00_710a; // 203.0.113.10 (off-link -> goes via GW4)
    let pkt = redirect4(remote, 0x0a00_00ff); // 10.0.0.255, the directed broadcast
    assert!(matches!(
        ip.arrive(
            100,
            ToIp::Packet(IpInput::Ipv4 {
                bytes: &pkt,
                link: LinkCast::Unicast,
            })
        ),
        Arrival::Done
    ));
    assert_eq!(ip.host.next_hop4_for_at(ME4, remote, 0, 100), Some(GW4));
}

/// Linux's ip_rt_redirect drops a Redirect naming a gateway in 0.0.0.0/8:
/// such an address is only ever a source (RFC 1122 3.2.1.3). A host on
/// 10.0.0.2/1 has 0.0.0.5 on its connected subnet; the Redirect leaves the
/// path on its gateway.
#[test]
fn a_redirect_naming_a_this_network_gateway_is_dropped() {
    let limits = Limits::new(1504);
    let mut cfg = Config::new(1500);
    cfg.gateway4 = GW4;
    let mut ip = Ip::build(
        cfg,
        &limits,
        heap(&limits),
        &[Cidr4 {
            address: ME4,
            prefix: 1,
        }],
        &[],
        &[],
        &[],
    )
    .expect("10.0.0.2/1 builds");
    let remote: u32 = 0xcb00_710a; // 203.0.113.10 (off-link -> goes via GW4)
    assert_eq!(ip.host.next_hop4_for_at(ME4, remote, 0, 0), Some(GW4));
    let pkt = redirect4(remote, 0x0000_0005); // 0.0.0.5
    assert!(matches!(
        ip.arrive(
            100,
            ToIp::Packet(IpInput::Ipv4 {
                bytes: &pkt,
                link: LinkCast::Unicast,
            })
        ),
        Arrival::Done
    ));
    assert_eq!(ip.host.next_hop4_for_at(ME4, remote, 0, 100), Some(GW4));
}

/// Hands `ip` a Redirect that `redirect4_quoting` made.
fn take_redirect(ip: &mut Ip<Heap>, pkt: &[u8]) {
    assert!(matches!(
        ip.arrive(
            100,
            ToIp::Packet(IpInput::Ipv4 {
                bytes: pkt,
                link: LinkCast::Unicast,
            })
        ),
        Arrival::Done
    ));
}

/// A Redirect corrects the route of the host whose datagram it quotes (RFC
/// 1122 3.2.2.2). One quoting a datagram this host cannot have sent is
/// dropped, as Linux drops it, and the gateway learned before stays in use.
#[test]
fn a_redirect_about_another_hosts_datagram_is_dropped() {
    let remote: u32 = 0xcb00_710a; // 203.0.113.10 (off-link -> goes via GW4)
    let better: u32 = 0x0a00_00fe; // 10.0.0.254 (on-link)
    for source in [PEER4, 0xc633_6407, 0, 0x7f00_0001, 0x0a00_00ff, u32::MAX] {
        let mut ip = build_dual_stack();
        take_redirect(&mut ip, &redirect4(remote, better));
        assert_eq!(
            ip.host.next_hop4_for_at(ME4, remote, 0, 100),
            Some(better),
            "the host's own is followed"
        );
        take_redirect(&mut ip, &redirect4_quoting(source, remote + 1, better));
        assert_eq!(
            ip.host.next_hop4_for_at(ME4, remote, 0, 100),
            Some(better),
            "still followed after one quoting a datagram from {source:#x}"
        );
    }
}

/// A Redirect naming one of the host's own addresses would send the path's
/// datagrams to the host itself, and one naming its sender changes no
/// route. Linux drops both; the gateway learned before stays in use.
#[test]
fn a_redirect_naming_no_other_gateway_is_dropped() {
    let remote: u32 = 0xcb00_710a; // 203.0.113.10 (off-link -> goes via GW4)
    let better: u32 = 0x0a00_00fe; // 10.0.0.254 (on-link)
    for named in [ME4, GW4] {
        let mut ip = build_dual_stack();
        take_redirect(&mut ip, &redirect4(remote, better));
        take_redirect(&mut ip, &redirect4(remote + 1, named));
        assert_eq!(
            ip.host.next_hop4_for_at(ME4, remote + 1, 0, 100),
            Some(GW4),
            "the path keeps its gateway after one naming {named:#x}"
        );
        assert_eq!(
            ip.host.next_hop4_for_at(ME4, remote, 0, 100),
            Some(better),
            "the learned one is kept after one naming {named:#x}"
        );
    }
}

/// Under `any_ip` the host sends from an address its routes point at
/// itself, so a Redirect quoting a datagram from there is followed.
#[test]
fn a_redirect_about_a_datagram_from_an_address_taken_in_is_followed() {
    let limits = Limits::new(1504);
    let mut cfg = Config::new(1500);
    cfg.gateway4 = GW4;
    let mut ip = Ip::new(cfg, &limits, heap(&limits)).expect("the arenas fit");
    ip.set_any_ip(0, true);
    assert!(ip.host.add4(Cidr4 {
        address: ME4,
        prefix: 24,
    }));
    assert!(ip.host.add_route4(
        0,
        Route4 {
            prefix: 0xc633_6400, // 198.51.100.0/24
            prefix_len: 24,
            gateway: ME4,
            expires_at: u64::MAX,
        }
    ));
    let taken: u32 = 0xc633_6407;
    let remote: u32 = 0xcb00_710a;
    let better: u32 = 0x0a00_00fe;
    take_redirect(&mut ip, &redirect4_quoting(taken, remote, better));
    assert_eq!(
        ip.host.next_hop4_for_at(taken, remote, 0, 100),
        Some(better)
    );
}

/// A gateway learned from a Redirect that becomes the host's own address is
/// not kept over the change: the path goes by its route again.
#[test]
fn a_learned_gateway_that_becomes_ours_is_not_kept() {
    let remote: u32 = 0xcb00_710a; // 203.0.113.10 (off-link -> goes via GW4)
    let better: u32 = 0x0a00_00fe; // 10.0.0.254 (on-link)
    let mut ip = build_dual_stack();
    take_redirect(&mut ip, &redirect4(remote, better));
    let learned = ip.host.take_redirect4(100);
    assert!(ip.host.add4(Cidr4 {
        address: better,
        prefix: 24,
    }));
    ip.host.keep_redirect4(100, learned);
    assert_eq!(ip.host.next_hop4_for_at(ME4, remote, 0, 100), Some(GW4));
}

/// Under `any_ip` a gateway the host takes datagrams for is the host itself:
/// a Redirect naming it is dropped, and a learned one is not kept.
#[test]
fn a_gateway_taken_in_is_not_followed() {
    let remote: u32 = 0xcb00_710a; // 203.0.113.10 (off-link -> goes via GW4)
    let better: u32 = 0x0a00_00fe; // 10.0.0.254 (on-link)
    let limits = Limits::new(1504);
    let host = || {
        let mut cfg = Config::new(1500);
        cfg.gateway4 = GW4;
        let mut ip = Ip::new(cfg, &limits, heap(&limits)).expect("the arenas fit");
        ip.set_any_ip(0, true);
        assert!(ip.host.add4(Cidr4 {
            address: ME4,
            prefix: 24,
        }));
        ip
    };
    let ours = Route4 {
        prefix: better,
        prefix_len: 32,
        gateway: ME4,
        expires_at: u64::MAX,
    };
    let mut ip = host();
    assert!(ip.host.add_route4(0, ours));
    take_redirect(&mut ip, &redirect4(remote, better));
    assert_eq!(ip.host.next_hop4_for_at(ME4, remote, 0, 100), Some(GW4));
    let mut ip = host();
    take_redirect(&mut ip, &redirect4(remote, better));
    assert_eq!(ip.host.next_hop4_for_at(ME4, remote, 0, 100), Some(better));
    let learned = ip.host.take_redirect4(100);
    assert!(ip.host.add_route4(0, ours));
    ip.host.keep_redirect4(100, learned);
    assert_eq!(ip.host.next_hop4_for_at(ME4, remote, 0, 100), Some(GW4));
}

/// RFC 1122 3.3.1.1: the destination is on a connected network when it
/// matches the source under the source's address mask, and an address held
/// with two masks has both. With 10.0.0.2 held under /24 and /8, 10.5.0.1 is
/// on-link from 10.0.0.2, whichever entry comes first. From 10.0.0.3 (only
/// /24), and to the net of another address, the datagram goes through the
/// gateway (Linux sends both directly; DEVIATIONS.md).
#[test]
fn every_mask_of_the_source_counts() {
    let gw = 0x0a00_00fe;
    let hop = |held: &[Cidr4], from: u32, to: u32| {
        let limits = Limits::new(1504);
        let mut c = Config::new(1500);
        c.gateway4 = gw;
        let ip = Ip::build(c, &limits, heap(&limits), held, &[], &[], &[]).expect("built");
        ip.host.next_hop4_for_at(from, to, 0, 0)
    };
    let (a24, b24) = (
        Cidr4 {
            address: 0x0a00_0002,
            prefix: 24,
        },
        Cidr4 {
            address: 0x0a00_0003,
            prefix: 24,
        },
    );
    let a8 = Cidr4 {
        address: 0x0a00_0002,
        prefix: 8,
    };
    let c24 = Cidr4 {
        address: 0xc0a8_0102,
        prefix: 24,
    };
    assert_eq!(hop(&[a24, b24], 0x0a00_0002, 0x0a05_0001), Some(gw));
    assert_eq!(
        hop(&[a24, b24, a8], 0x0a00_0002, 0x0a05_0001),
        Some(0x0a05_0001)
    );
    assert_eq!(
        hop(&[a8, a24, b24], 0x0a00_0002, 0x0a05_0001),
        Some(0x0a05_0001)
    );
    assert_eq!(hop(&[a24, b24, a8], 0x0a00_0003, 0x0a05_0001), Some(gw));
    assert_eq!(hop(&[a24, b24, a8], 0x0a00_0002, 0x0b00_0001), Some(gw));
    assert_eq!(hop(&[a24, b24, c24], 0x0a00_0002, 0xc0a8_0132), Some(gw));
    assert_eq!(
        hop(&[a24, b24, c24], 0xc0a8_0102, 0xc0a8_0132),
        Some(0xc0a8_0132)
    );
}
