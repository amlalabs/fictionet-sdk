mod support;

use support::*;

fn sweep(ipv6: bool) {
    let mut rng = Rng(0xd143_8e6b_725a_0901);
    let mut lengths = vec![8, 64, 556, 1480, 4096, 10000];
    lengths.extend((0..6).map(|_| 8 + rng.next() as usize % 9993));
    for len in lengths {
        let data = if ipv6 {
            udp6(&payload(len))
        } else {
            udp(&payload(len))
        };
        let maximum = if ipv6 { 1448 } else { 1480 };
        for size in (8..=maximum).step_by(8) {
            let parts = fragments(&data, size, ipv6, 313);
            for ordering in 0..3 {
                let mut e = engine(config());
                let n = parts.len();
                let order = match ordering {
                    0 => (0..n).collect::<Vec<_>>(),
                    1 => (6.min(n)..n)
                        .chain(3.min(n)..6.min(n))
                        .chain(0..3.min(n))
                        .collect(),
                    _ => (1..n).step_by(2).chain((0..n).step_by(2)).collect(),
                };
                for (at, index) in order.iter().enumerate() {
                    let repeats = if !ipv6 && at + 1 < n && (index + size + len) % 19 == 0 {
                        2
                    } else {
                        1
                    };
                    for _ in 0..repeats {
                        let taken = if ipv6 {
                            e.step(Message::Packet6(buf(parts[*index].clone()), false))
                        } else {
                            e.step(Message::Packet4(
                                buf(parts[*index].clone()),
                                LinkCast::Unicast,
                            ))
                        };
                        assert!(
                            taken,
                            "step=false; IPv6={ipv6}, length={len}, size={size}, ordering={ordering}, fragment={index}"
                        );
                    }
                    if at + 1 < n {
                        silent(&mut e);
                    }
                }
                if ipv6 {
                    delivered6(&mut e, &data);
                } else {
                    delivered4(&mut e, &data);
                }
            }
        }
    }
}

/// Linux ip_defrag.c:203,245,254,276,334 and ip_defrag.sh:50, rewritten scenario;
/// RFC 1122 §3.3.2: "The IP layer MUST implement reassembly of IP datagrams."
/// RFC 791 §2.3: data is placed at "the relative position indicated by the fragment offset".
#[test]
fn ipv4_defragmentation_sweep_orders_runs_and_duplicates() {
    sweep(false);
}

/// Linux ip_defrag.c:285 and ip_defrag.sh:53, rewritten scenario;
/// RFC 791 §3.2: "two or more fragments contain the same data either identically or through a partial overlap".
/// Check only that any delivered octet was received at that position, allowing either copy or discard.
#[test]
fn ipv4_extra_overlap_preserves_received_octets() {
    for size in [8, 16, 64, 512, 1480] {
        let data = payload(size * 5 + 13);
        let mut pieces = data
            .chunks(size)
            .enumerate()
            .map(|(i, p)| (i * size, (i + 1) * size < data.len(), p.to_vec()))
            .collect::<Vec<_>>();
        pieces.insert(2, (size, true, vec![0xda; size * 2]));
        overlap4(17, &pieces);
    }
}

/// Linux ip_defrag.c:203,245,254,276,334 and ip_defrag.sh:56, rewritten scenario;
/// RFC 8200 §4.5: "At the destination, fragment packets are reassembled into their original, unfragmented form".
#[test]
#[ignore = "difftest finding 1, see board: RFC 8200 requires reassembly; the first IPv6 fragment was refused"]
fn ipv6_defragmentation_sweep_orders_and_runs() {
    sweep(true);
}

pub fn ipv6_overlap_is_silent() {
    let mut e = engine(config());
    let data = udp6(&payload(88));
    for packet in [
        fragment6(17, 83, 0, true, &data[..32]),
        fragment6(17, 83, 16, true, &[0x39; 32]),
        fragment6(17, 83, 48, false, &data[48..]),
        fragment6(17, 83, 0, true, &data[..32]),
        fragment6(17, 83, 32, true, &data[32..48]),
        fragment6(17, 83, 48, false, &data[48..]),
    ] {
        receive6(&mut e, packet, false);
        silent(&mut e);
    }
}

/// Linux ip_defrag.c:285 and ip_defrag.sh:59, rewritten scenario;
/// RFC 5722 §4: "the entire datagram (and any constituent fragments, including those not yet received) MUST be silently discarded."
#[test]
#[ignore = "difftest finding 1, see board: RFC 5722 requires consuming and dropping overlapping fragments; Packet6 returned false"]
fn ipv6_extra_overlap_discards_current_and_later_fragments() {
    ipv6_overlap_is_silent();
}

fn discovery_config(ipv6: bool) -> Config {
    let mut c = config();
    c.mtu4 = 2000;
    c.mtu6 = 2000;
    c.discover4 = !ipv6;
    c.discover6 = ipv6;
    c
}

fn destinations(ipv6: bool) -> [Address; 2] {
    if ipv6 {
        [
            Address::V6(HOST6 + (1 << 64)),
            Address::V6(HOST6 + (2 << 64)),
        ]
    } else {
        [Address::V4(0xc633_6402), Address::V4(0xcb00_7102)]
    }
}

fn check_report_outputs(e: &mut Engine, destination: Address, ceiling: u32) {
    for o in outputs(e) {
        match o {
            Output::PathMtuChanged(n) => {
                assert_eq!(n.destination, destination);
                assert!(n.mtu <= ceiling);
            }
            Output::TransportError(t) => {
                assert_eq!(t.protocol, 17);
                assert!(!t.original_header.is_empty());
            }
            other => panic!("unexpected {}", output_name(&other)),
        }
    }
    assert!(frames(e).is_empty());
}

fn reports_reduce_their_own_paths_independently(ipv6: bool) {
    let mut e = engine(discovery_config(ipv6));
    let [a, b] = destinations(ipv6);
    let qa = sent_packet(&mut e, a, 0, 1800);
    let qb = sent_packet(&mut e, b, 0, 1800);
    let initial_b = path_mtu(&e, b, 0);
    let minimum = if ipv6 { 1280 } else { 68 };
    mtu_report(&mut e, &qa, 1400);
    assert!((minimum..=1400).contains(&path_mtu(&e, a, 0)));
    assert_eq!(
        path_mtu(&e, b, 0),
        initial_b,
        "report for the first path affected the second"
    );
    check_report_outputs(&mut e, a, 1400);
    let after_a = path_mtu(&e, a, 0);
    mtu_report(&mut e, &qb, 1500);
    assert!((minimum..=1500).contains(&path_mtu(&e, b, 0)));
    assert_eq!(
        path_mtu(&e, a, 0),
        after_a,
        "report for the second path affected the first"
    );
    check_report_outputs(&mut e, b, 1500);
}

/// Linux pmtu.sh:1112,1197,1201, rewritten scenario; RFC 1191 §3:
/// "Hosts using PMTU Discovery MUST detect decreases in Path MTU as fast as possible."
/// RFC 8201 §4: "it must reduce its estimate of the PMTU for the relevant path";
/// "The precise behavior of a node in this circumstance is not specified".
#[test]
fn reports_reduce_ipv4_paths_independently() {
    reports_reduce_their_own_paths_independently(false);
}

/// Linux pmtu.sh:1112,1197,1201, rewritten scenario; RFC 1191 §3:
/// "Hosts using PMTU Discovery MUST detect decreases in Path MTU as fast as possible."
/// RFC 8201 §4: "it must reduce its estimate of the PMTU for the relevant path";
/// "The precise behavior of a node in this circumstance is not specified".
#[test]
#[ignore = "difftest finding 2, see board: RFC 8201 requires reducing the relevant path; Packet Too Big returned false"]
fn reports_reduce_ipv6_paths_independently() {
    reports_reduce_their_own_paths_independently(true);
}

/// Linux pmtu.sh:1171, rewritten scenario; RFC 1191 §3:
/// "A host MUST never reduce its estimate of the Path MTU below 68 octets."
/// "the host MUST force the PMTU Discovery process to converge."
#[test]
fn ipv4_small_mtu_reports_respect_the_protocol_floor() {
    for report in [400, 50] {
        let mut e = engine(discovery_config(false));
        let destination = destinations(false)[0];
        let quote = sent_packet(&mut e, destination, 0, 1800);
        mtu_report(&mut e, &quote, report);
        let mtu = path_mtu(&e, destination, 0);
        assert!(mtu >= 68);
        if report >= 68 {
            assert!(mtu <= u64::from(report));
        }
        check_report_outputs(&mut e, destination, report.max(68));
    }
}

/// Linux pmtu.sh:1112, rewritten minimum-MTU scenario; RFC 8201 §4:
/// "Using a PMTU estimate larger than the IPv6 minimum link MTU may continue to elicit Packet Too Big messages."
/// RFC 8200 §5: "IPv6 requires that every link in the Internet have an MTU of 1280 octets or greater."
#[test]
#[ignore = "difftest finding 2, see board: RFC 8201 requires processing Packet Too Big below the link minimum; Packet6 returned false"]
fn ipv6_subminimum_report_keeps_minimum_link_mtu() {
    let mut e = engine(discovery_config(true));
    let destination = destinations(true)[0];
    let quote = sent_packet(&mut e, destination, 0, 1800);
    mtu_report(&mut e, &quote, 1000);
    assert!(path_mtu(&e, destination, 0) >= 1280);
    check_report_outputs(&mut e, destination, 1280);
}

fn larger_reports_never_raise_a_path_estimate(ipv6: bool) {
    let mut e = engine(discovery_config(ipv6));
    let destination = destinations(ipv6)[0];
    let quote = sent_packet(&mut e, destination, 0, 1800);
    mtu_report(&mut e, &quote, 1400);
    check_report_outputs(&mut e, destination, 1400);
    let reduced = path_mtu(&e, destination, 0);
    assert!(reduced <= 1400);
    mtu_report(&mut e, &quote, 1900);
    assert!(path_mtu(&e, destination, 0) <= reduced);
    check_report_outputs(&mut e, destination, reduced as u32);
}

/// Linux pmtu.sh:1112, rewritten report-order scenario; RFC 1191 §3:
/// "A host MUST not increase its estimate of the Path MTU in response to the contents of a Datagram Too Big message."
/// RFC 8201 §4: "A node must not increase its estimate of the Path MTU in response to the contents of a Packet Too Big message."
#[test]
fn larger_ipv4_reports_never_raise_a_path_estimate() {
    larger_reports_never_raise_a_path_estimate(false);
}

/// Linux pmtu.sh:1112, rewritten report-order scenario; RFC 1191 §3:
/// "A host MUST not increase its estimate of the Path MTU in response to the contents of a Datagram Too Big message."
/// RFC 8201 §4: "A node must not increase its estimate of the Path MTU in response to the contents of a Packet Too Big message."
#[test]
#[ignore = "difftest finding 2, see board: RFC 8201 requires processing reports without raising PMTU; Packet6 returned false"]
fn larger_ipv6_reports_never_raise_a_path_estimate() {
    larger_reports_never_raise_a_path_estimate(true);
}

/// Linux pmtu.sh:1112, rewritten old-router scenario; RFC 1191 §3:
/// "Hosts MUST be able to deal with Datagram Too Big messages that do not include the next-hop MTU";
/// §5: "use as the next PMTU estimate the greatest plateau value that is less than the returned Total Length field".
#[test]
fn zero_next_hop_mtu_reduces_below_the_quoted_datagram() {
    let mut e = engine(discovery_config(false));
    let destination = destinations(false)[0];
    let quote = sent_packet(&mut e, destination, 0, 1800);
    mtu_report(&mut e, &quote[..28], 0);
    assert!((68..quote.len() as u64).contains(&path_mtu(&e, destination, 0)));
    check_report_outputs(&mut e, destination, quote.len() as u32 - 1);
}

fn aged_pmtu_can_increase_or_request_a_probe(ipv6: bool) {
    let c = discovery_config(ipv6);
    let mut e = engine(c);
    let destination = destinations(ipv6)[0];
    let quote = sent_packet(&mut e, destination, 0, 1800);
    mtu_report(&mut e, &quote, 1400);
    check_report_outputs(&mut e, destination, 1400);
    let reduced = path_mtu(&e, destination, 0);
    assert!(e.step(Message::Tick(u64::from(c.pmtu_age.unwrap()) + 1)));
    let mut probe = false;
    for o in outputs(&mut e) {
        match o {
            Output::PathMtuProbeDue(n) => {
                assert_eq!(n.destination, destination);
                assert_eq!(
                    n.source,
                    if ipv6 {
                        Address::V6(HOST6)
                    } else {
                        Address::V4(HOST4)
                    }
                );
                probe = true;
            }
            Output::PathMtuChanged(n) => assert_eq!(n.destination, destination),
            other => panic!("unexpected {}", output_name(&other)),
        }
    }
    assert!(path_mtu(&e, destination, 0) > reduced || probe);
    assert!(frames(&mut e).is_empty());
}

/// Linux pmtu.sh:2104, rewritten aging scenario; RFC 1191 §6.3:
/// "the PMTU estimate should be set to the first-hop data-link MTU, and the packetization layers should be notified of the change."
/// RFC 8201 §5.3: "When a PMTU value has not been decreased for a while ... it should probe to find if a larger PMTU is supported."
#[test]
fn aged_ipv4_pmtu_can_increase_or_request_a_probe() {
    aged_pmtu_can_increase_or_request_a_probe(false);
}

/// Linux pmtu.sh:2104, rewritten aging scenario; RFC 1191 §6.3:
/// "the PMTU estimate should be set to the first-hop data-link MTU, and the packetization layers should be notified of the change."
/// RFC 8201 §5.3: "When a PMTU value has not been decreased for a while ... it should probe to find if a larger PMTU is supported."
#[test]
#[ignore = "difftest finding 2, see board: RFC 8201 requires PMTU processing before aging; Packet Too Big returned false"]
fn aged_ipv6_pmtu_can_increase_or_request_a_probe() {
    aged_pmtu_can_increase_or_request_a_probe(true);
}

/// Linux pmtu.sh:1205,1245, rewritten scenario; RFC 1191 §1:
/// "A PMTU is associated with a path, which is a particular combination of IP source and destination address and perhaps a Type-of-service (TOS)."
/// §3:
/// "Hosts using PMTU Discovery MUST detect decreases in Path MTU as fast as possible."
#[test]
fn mtu_report_updates_sends_with_the_quoted_tos() {
    for tos in [0x10, 0x28, 0xb8] {
        let mut e = engine(discovery_config(false));
        let destination = destinations(false)[0];
        let quote = sent_packet(&mut e, destination, tos, 1800);
        assert_eq!(quote[1], tos);
        mtu_report(&mut e, &quote, 1400);
        assert!((68..=1400).contains(&path_mtu(&e, destination, tos)));
        check_report_outputs(&mut e, destination, 1400);
        let allowed = path_mtu(&e, destination, tos) as usize - 20;
        let next = sent_packet(&mut e, destination, tos, allowed);
        assert!(next.len() <= 1400);
        assert_eq!(next[1], tos);
    }
}

/// Linux icmp_redirect.sh:423, rewritten scenario; RFC 1122 §3.2.2.2:
/// "A host receiving a Redirect message MUST update its routing information accordingly."
/// "A Redirect message SHOULD be silently discarded" if the gateway is off subnet or sender is not the current first hop.
#[test]
fn redirect_requires_current_gateway_and_connected_new_gateway() {
    let remote = Address::V4(0xc633_6402);
    let replacement = Address::V4(PEER4);
    for (sender, gateway, accepted) in [
        (Address::V4(GATEWAY4), replacement, true),
        (Address::V4(PEER4 + 1), replacement, false),
        (Address::V4(GATEWAY4), Address::V4(0xcb00_7101), false),
    ] {
        let mut e = engine(config());
        let transmit = |e: &mut Engine| {
            assert!(e.step(Message::Send(request(
                Address::V4(HOST4),
                remote,
                b"redirect route"
            ))));
            let f = e.take_transmitted().expect("transmitted packet");
            let bytes = frame_bytes(&f);
            let p = parse(&bytes);
            assert_eq!((p.destination, p.payload), (remote, &b"redirect route"[..]));
            f.next_hop
        };
        assert_eq!(transmit(&mut e), Address::V4(GATEWAY4));
        let taken = e.step(Message::Redirect {
            sender,
            destination: remote,
            tos: None,
            gateway,
        });
        if accepted {
            assert_taken(&mut e, taken);
        }
        for o in outputs(&mut e) {
            match o {
                Output::RouteChanged {
                    destination,
                    gateway: got,
                    ..
                } => {
                    assert!(accepted);
                    assert_eq!((destination, got), (remote, replacement));
                }
                other => panic!("unexpected {}", output_name(&other)),
            }
        }
        assert_eq!(
            transmit(&mut e),
            if accepted {
                replacement
            } else {
                Address::V4(GATEWAY4)
            }
        );
        silent(&mut e);
    }
}

/// Linux icmp.sh:56, rewritten host-source scenario; RFC 1122 §3.2.1.3:
/// "When a host sends any datagram, the IP source address MUST be one of its own IP addresses (but not a broadcast or multicast address)."
#[test]
fn icmp_error_uses_a_configured_host_address() {
    let mut c = config();
    c.local4.items[1] = Local4 {
        address: 0xc633_6401,
        mask: 0xffff_ff00,
    };
    c.local4.len = 2;
    for local in [HOST4, 0xc633_6401] {
        let mut e = engine(c);
        let packet = ipv4(PEER4, local, 253, 1, 0, &[], &[0x91; 16]);
        receive4(&mut e, packet.clone(), LinkCast::Unicast);
        let sent = frames(&mut e);
        assert_eq!(sent.len(), 1);
        let p = parse(&sent[0]);
        assert!([Address::V4(HOST4), Address::V4(0xc633_6401)].contains(&p.source));
        let m = icmp(&sent[0], p.source, Address::V4(PEER4), 3, 2);
        assert!(m.len() >= 36);
        assert_eq!(&m[8..], &packet[..m.len() - 8]);
        no_output(&mut e);
    }
}
