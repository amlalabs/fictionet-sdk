//! What RFC 768, RFC 1122 4.1 (with the 3.2.2 limits on ICMP errors), RFC
//! 8200 8.1 and RFC 4443 2.4 require of UDP, checked through the engine's
//! interface. Where the RFCs leave a choice, the property is checked, not
//! the engine's pick.

mod support;

use fictionet_engine_udp::{
    Address, Command, DropReason, FromUdp, HostUp, IpRequest, Query, Reply, SendRefusal,
};
use support::*;

const HERE4: Address = v4(192, 0, 2, 1);
const THERE4: Address = v4(198, 51, 100, 2);
const HERE6: Address = v6([0x2001, 0xdb8, 0, 0, 0, 0, 0, 1]);
const THERE6: Address = v6([0x2001, 0xdb8, 1, 0, 0, 0, 0, 2]);

const fn pairs() -> [(Address, Address); 2] {
    [(HERE4, THERE4), (HERE6, THERE6)]
}

fn reported(udp: &mut Engine) -> bool {
    match next_out(udp) {
        Some(IpRequest::<Mem>::PortUnreachable(_)) => true,
        None => false,
        Some(_) => panic!("only a report could wait"),
    }
}

/// RFC 1122 4.1.3.1: a datagram to a port with no listener asks IP for
/// Port Unreachable, and the whole datagram goes with the request, so IP
/// can quote its header (RFC 792; RFC 4443 3.1 "as much of invoking packet
/// as possible").
#[test]
fn a_datagram_to_no_port_asks_for_port_unreachable_with_the_datagram() {
    for (here, there) in pairs() {
        let mut udp = engine(Host::new(&[here]));
        let bytes = build(&there, &here, (4000, 4001), b"nobody listens");
        arrive(&mut udp, &datagram(there, here, bytes.clone()));
        match next_out(&mut udp) {
            Some(IpRequest::<Mem>::PortUnreachable(p)) => {
                let d = p.datagram.datagram;
                assert_eq!(d.bytes.as_ref(), &bytes[..]);
                assert!(d.source.same(&there) && d.destination.same(&here));
            }
            _ => panic!("a report is asked for"),
        }
        assert!(next_out(&mut udp).is_none());
    }
}

/// RFC 1122 3.2.2: "An ICMP error message MUST NOT be sent as the result
/// of receiving ... a datagram destined to an IP broadcast or IP multicast
/// address"; RFC 4443 2.4 (e.3) the same for IPv6 multicast. Nor where IP
/// says no (link-layer broadcast, a source that is not one host, rate
/// limits), nor when reports are turned off (4.1.3.1 is a SHOULD).
#[test]
fn no_port_unreachable_for_groups_or_where_forbidden() {
    let groups = [
        v4(255, 255, 255, 255),
        v4(224, 0, 0, 1),
        v4(239, 255, 255, 250),
        v6([0xff02, 0, 0, 0, 0, 0, 0, 0xfb]),
        v6([0xff05, 0, 0, 0, 0, 0, 1, 3]),
    ];
    for group in groups {
        let (here, there) = if group.is_v4() {
            (HERE4, THERE4)
        } else {
            (HERE6, THERE6)
        };
        let mut udp = engine(Host::new(&[here]));
        let mut d = datagram(there, group, build(&there, &group, (5353, 5353), b"m"));
        d.specific_destination = here;
        arrive(&mut udp, &d);
        assert!(!reported(&mut udp), "{group:?}");
        assert_eq!(udp.drops(DropReason::NoPort), 1);
    }
    for (here, there) in pairs() {
        let mut udp = engine(Host::new(&[here]));
        let mut d = datagram(there, here, build(&there, &here, (1, 2), b"x"));
        d.reply_allowed = false;
        arrive(&mut udp, &d);
        let mut d = datagram(there, here, build(&there, &here, (1, 2), b"x"));
        d.directed_broadcast = true;
        arrive(&mut udp, &d);
        assert!(!reported(&mut udp));
        assert_eq!(udp.drops(DropReason::NoPort), 2);

        let mut c = config();
        c.report_unreachable = false;
        let mut quiet = engine_with(Host::new(&[here]), c);
        arrive(
            &mut quiet,
            &datagram(there, here, build(&there, &here, (1, 2), b"x")),
        );
        assert!(!reported(&mut quiet));
    }
}

/// RFC 1122 4.1.3.4: a datagram whose non-zero checksum is wrong is
/// "silently" discarded: no delivery and no ICMP error, even when no port
/// listens. RFC 8200 8.1: over IPv6 a zero checksum is discarded too.
#[test]
fn a_bad_checksum_is_discarded_silently() {
    for (here, there) in pairs() {
        let mut udp = engine(Host::new(&[here]));
        let b = bind(&mut udp, None, 2).expect("a free port");
        let good = build(&there, &here, (1, 2), b"checked");
        for at in [6, 7, 8, 14] {
            let mut bad = good.clone();
            bad[at] ^= 0x01;
            arrive(&mut udp, &datagram(there, here, bad));
        }
        let mut to_nobody = build(&there, &here, (1, 3), b"checked");
        to_nobody[9] ^= 0x80;
        arrive(&mut udp, &datagram(there, here, to_nobody));
        assert_eq!(udp.drops(DropReason::BadChecksum), 5);
        assert!(received(&mut udp, &b).is_none());
        assert!(next_out(&mut udp).is_none());

        let mut zero = build(&there, &here, (1, 3), b"unchecked");
        zero[6] = 0;
        zero[7] = 0;
        arrive(&mut udp, &datagram(there, here, zero));
        if here.is_v4() {
            // Over IPv4 a zero field means no checksum (RFC 768): the
            // datagram is valid, and no port listens on 3.
            assert!(reported(&mut udp));
        } else {
            assert!(next_out(&mut udp).is_none());
            assert_eq!(udp.drops(DropReason::Ipv6ZeroChecksum), 1);
        }
    }
}

/// RFC 768: Length counts the header and the data; octets IP passes beyond
/// it are not data and not summed. Linux trims them the same way
/// (`pskb_trim_rcsum`). A Length beyond what IP passed is discarded.
#[test]
fn octets_past_the_length_are_not_data() {
    for (here, there) in pairs() {
        let mut udp = engine(Host::new(&[here]));
        let b = bind(&mut udp, None, 2).expect("a free port");
        let mut bytes = build(&there, &here, (1, 2), b"odd");
        bytes.extend_from_slice(&[0xde, 0xad, 0xbe, 0xef, 0x01]);
        arrive(&mut udp, &datagram(there, here, bytes));
        let r = received(&mut udp, &b).expect("delivered");
        assert_eq!(data(&r), b"odd");

        let mut long = build(&there, &here, (1, 2), b"odd");
        long[5] += 1;
        arrive(&mut udp, &datagram(there, here, long));
        assert_eq!(udp.drops(DropReason::BadLength), 1);
        arrive(&mut udp, &datagram(there, here, vec![0, 1, 0, 2, 0]));
        assert_eq!(udp.drops(DropReason::Short), 1);
        assert!(received(&mut udp, &b).is_none());
    }
}

/// RFC 768: the data is "padded with zero octets at the end (if necessary)
/// to make a multiple of two octets" for the sum; and the pseudo-header has
/// the IP header's destination, which for a broadcast is the broadcast
/// address, not the local address IP picked (RFC 1122 4.1.3.5).
#[test]
fn the_sum_pads_odd_data_and_uses_the_ip_destination() {
    let mut c = config();
    c.receive_buffer = 480;
    let mut udp = engine_with(Host::new(&[HERE4]), c);
    let b = bind(&mut udp, None, 67).expect("a free port");
    for len in [1usize, 3, 255, 471] {
        let payload = pattern(len, len as u64);
        let mut d = datagram(THERE4, HERE4, build(&THERE4, &HERE4, (68, 67), &payload));
        d.specific_destination = HERE4;
        arrive(&mut udp, &d);
        assert_eq!(
            data(&received(&mut udp, &b).expect("delivered")),
            &payload[..]
        );
    }
    let broadcast = v4(255, 255, 255, 255);
    let mut d = datagram(
        v4(0, 0, 0, 0),
        broadcast,
        build(&v4(0, 0, 0, 0), &broadcast, (68, 67), b"discover"),
    );
    d.specific_destination = HERE4;
    arrive(&mut udp, &d);
    let r = received(&mut udp, &b).expect("delivered");
    assert!(r.destination.same(&broadcast) && r.specific_destination.same(&HERE4));
    assert!(r.checksummed);
    // The same datagram summed with the local address does not verify.
    let mut d = datagram(
        v4(0, 0, 0, 0),
        broadcast,
        build(&v4(0, 0, 0, 0), &HERE4, (68, 67), b"discover"),
    );
    d.specific_destination = HERE4;
    arrive(&mut udp, &d);
    assert_eq!(udp.drops(DropReason::BadChecksum), 1);
}

/// RFC 768: the source port is optional, zero when unused; the datagram is
/// still delivered.
#[test]
fn a_source_port_of_zero_is_delivered() {
    for (here, there) in pairs() {
        let mut udp = engine(Host::new(&[here]));
        let b = bind(&mut udp, None, 2).expect("a free port");
        arrive(
            &mut udp,
            &datagram(there, here, build(&there, &here, (0, 2), b"anon")),
        );
        assert_eq!(received(&mut udp, &b).expect("delivered").source_port, 0);
    }
}

/// RFC 1122 4.1.3.6: "A UDP datagram received with an invalid IP source
/// address (e.g., a broadcast or multicast address) must be discarded by
/// UDP or by the IP layer"; RFC 4291 2.7 for IPv6 multicast sources.
#[test]
fn a_group_source_is_discarded() {
    for (source, here) in [
        (v4(255, 255, 255, 255), HERE4),
        (v4(224, 0, 0, 5), HERE4),
        (v6([0xff02, 0, 0, 0, 0, 0, 0, 1]), HERE6),
    ] {
        let mut udp = engine(Host::new(&[here]));
        let b = bind(&mut udp, None, 2).expect("a free port");
        arrive(
            &mut udp,
            &datagram(source, here, build(&source, &here, (1, 2), b"x")),
        );
        arrive(
            &mut udp,
            &datagram(source, here, build(&source, &here, (1, 9), b"x")),
        );
        assert!(received(&mut udp, &b).is_none());
        assert!(next_out(&mut udp).is_none(), "no ICMP error to a group");
        assert_eq!(udp.drops(DropReason::InvalidSource), 2);
    }
}

/// RFC 1122 4.1.3.4 (a MAY): an engine set to require checksums discards
/// IPv4 datagrams without one.
#[test]
fn a_required_checksum_discards_unchecksummed_ipv4() {
    let mut c = config();
    c.require_checksum = true;
    let mut udp = engine_with(Host::new(&[HERE4]), c);
    let b = bind(&mut udp, None, 2).expect("a free port");
    let mut bytes = build(&THERE4, &HERE4, (1, 2), b"x");
    bytes[6] = 0;
    bytes[7] = 0;
    arrive(&mut udp, &datagram(THERE4, HERE4, bytes));
    assert!(received(&mut udp, &b).is_none());
    assert_eq!(udp.drops(DropReason::NoChecksum), 1);
    arrive(
        &mut udp,
        &datagram(THERE4, HERE4, build(&THERE4, &HERE4, (1, 2), b"x")),
    );
    assert!(received(&mut udp, &b).expect("delivered").checksummed);
}

/// RFC 8200 8.1: "the UDP checksum is not optional" over IPv6, so a send
/// that asks for none still carries one; over IPv4 RFC 768 lets the
/// sender omit it, and the field is then zero.
#[test]
fn checksums_off_are_computed_over_ipv6_and_zero_over_ipv4() {
    let mut udp = engine(Host::new(&[HERE4, HERE6]));
    let b = bind(&mut udp, None, 2).expect("a free port");
    let mut s = request(b, THERE6, 3, b"x");
    s.checksum_off = true;
    assert_eq!(send(&mut udp, s), Ok(HERE6));
    let bytes = wire(&outgoing(&mut udp));
    assert_eq!(
        u16::from_be_bytes([bytes[6], bytes[7]]),
        rfc_field(&HERE6, &THERE6, &bytes),
        "the checksum RFC 768 defines is sent"
    );
    let mut s = request(b, THERE4, 3, b"x");
    s.checksum_off = true;
    assert_eq!(send(&mut udp, s), Ok(HERE4));
    let bytes = wire(&outgoing(&mut udp));
    assert_eq!(&bytes[6..8], &[0, 0]);
}

/// RFC 1122 4.1.3.5 and 3.2.1.3: the source is the application's when it
/// names one, which must be this host's and of the destination's family;
/// otherwise IP's `GET_SRCADDR` picks one.
#[test]
fn the_source_is_named_or_picked_by_ip() {
    let mut udp = engine(Host::new(&[HERE4]));
    let b = bind(&mut udp, None, 2).expect("a free port");
    assert_eq!(
        send(&mut udp, request(b, THERE6, 3, b"x")),
        Err(SendRefusal::NoSourceAddress)
    );
    let mut s = request(b, THERE6, 3, b"x");
    s.source = Some(HERE4);
    assert_eq!(send(&mut udp, s), Err(SendRefusal::FamilyMismatch));
    assert!(next_out(&mut udp).is_none());
    assert!(matches!(
        command(&mut udp, Command::<Mem>::Query(Query::SrcAddr { remote: THERE4, tos: 0 })),
        FromUdp::Reply(Reply::SrcAddr { local_address: Some(a) }) if a.same(&HERE4)
    ));
    assert!(matches!(
        command(
            &mut udp,
            Command::<Mem>::Query(Query::SrcAddr {
                remote: THERE6,
                tos: 0
            })
        ),
        FromUdp::Reply(Reply::SrcAddr {
            local_address: None
        })
    ));
}

/// RFC 1122 3.4 `ADVISE_DELIVPROB`: the advice goes to IP as given.
#[test]
fn advice_goes_to_ip() {
    let mut udp = engine(Host::new(&[HERE4]));
    let advice = Query::Advise {
        positive: false,
        local_address: HERE4,
        remote: THERE4,
        tos: 0x10,
    };
    assert!(matches!(
        command(&mut udp, Command::<Mem>::Query(advice)),
        FromUdp::Reply(Reply::Advise {
            positive: false,
            tos: 0x10,
            ..
        })
    ));
    assert!(matches!(
        next_out(&mut udp),
        Some(IpRequest::<Mem>::Query(Query::Advise {
            positive: false,
            local_address,
            remote,
            tos: 0x10,
        })) if local_address.same(&HERE4) && remote.same(&THERE4)
    ));
}

/// Port Unreachable reports and sends take turns toward IP; neither
/// starves the other. One report waits at a time; a datagram for no port
/// that comes meanwhile is still taken, since UDP never refuses IP a
/// datagram, and dropped without a report (4.1.3.1 is a SHOULD).
#[test]
fn reports_and_sends_take_turns() {
    let mut udp = engine(Host::new(&[HERE4]));
    let b = bind(&mut udp, None, 2).expect("a free port");
    for round in 1..=3u64 {
        arrive(
            &mut udp,
            &datagram(THERE4, HERE4, build(&THERE4, &HERE4, (1, 9), b"x")),
        );
        assert!(send(&mut udp, request(b, THERE4, 1, b"y")).is_ok());
        arrive(
            &mut udp,
            &datagram(THERE4, HERE4, build(&THERE4, &HERE4, (1, 9), b"z")),
        );
        assert_eq!(udp.drops(DropReason::NoPort), round);
        let first = next_out(&mut udp);
        let second = next_out(&mut udp);
        let kinds = [first, second].map(|o| match o {
            Some(IpRequest::<Mem>::Send(_)) => 's',
            Some(IpRequest::<Mem>::PortUnreachable(_)) => 'r',
            _ => '-',
        });
        assert!(kinds == ['s', 'r'] || kinds == ['r', 's'], "{kinds:?}");
        assert!(next_out(&mut udp).is_none());
    }
    assert_eq!(udp.drops(DropReason::Full), 0);
}

/// ICMP errors go up in the order IP gave them, with no receive request,
/// and are kept while the data budget is full (RFC 1122 4.1.3.3: "UDP MUST
/// pass to the application layer all ICMP error messages that it
/// receives"); the datagrams are held, oldest first, for receive requests
/// (RFC 768 User Interface: "receive operations on the receive ports").
#[test]
fn deliveries_keep_their_order_and_errors_are_not_blocked_by_data() {
    let mut c = config();
    c.receive_buffer = 2 * (8 + 1);
    let mut udp = engine_with(Host::new(&[HERE4]), c);
    let b = bind(&mut udp, None, 2).expect("a free port");
    let quoted = build(&HERE4, &THERE4, (2, 1), b"");
    let error = || icmp_error(3, 3, HERE4, THERE4, &quoted);
    let one = |i: u8| datagram(THERE4, HERE4, build(&THERE4, &HERE4, (1, 2), &[i]));
    arrive(&mut udp, &one(0));
    arrive_icmp(&mut udp, error());
    arrive(&mut udp, &one(1));
    arrive(&mut udp, &one(2));
    arrive_icmp(&mut udp, error());
    assert_eq!(udp.drops(DropReason::Full), 1, "the third datagram");
    // The errors go up as they came, with no receive request; the
    // datagrams wait for receive requests, oldest first.
    let mut errors = 0;
    while let Some(u) = up(&mut udp) {
        match u {
            HostUp::<Mem>::Icmp { handle, .. } => assert_eq!(handle, b.handle),
            _ => panic!("only ICMP errors go up unasked"),
        }
        errors += 1;
    }
    assert_eq!(errors, 2);
    let mut seen = Vec::new();
    while let Some(r) = received(&mut udp, &b) {
        seen.push(r.data[0]);
    }
    assert_eq!(seen, [0, 1]);
}

/// RFC 1122 4.1.3.5: "its specific-destination address MUST be passed up
/// to the application layer"; with it the source address and ports.
#[test]
fn a_delivery_names_both_ends() {
    for (here, there) in pairs() {
        let mut udp = engine(Host::new(&[here]));
        let b = bind(&mut udp, Some(here), 4242).expect("a free port");
        arrive(
            &mut udp,
            &datagram(there, here, build(&there, &here, (999, 4242), b"x")),
        );
        let r = received(&mut udp, &b).expect("delivered");
        assert!(r.source.same(&there) && r.destination.same(&here));
        assert!(r.specific_destination.same(&here));
        assert_eq!((r.source_port, r.destination_port), (999, 4242));
    }
}
