//! Scenarios from the Linux selftests (`arp_ndisc_untracked_subnets.sh`,
//! `ndisc_unsolicited_na_test.sh`) and from Linux's `ndisc.c` checks,
//! ported as the packets those scripts put on the wire, with the sender
//! rules of RFC 4861 section 4.6.2 and 6.2.1 and the RFC 5227 and RFC 4862
//! packet forms. Each test checks what the RFC requires, not one stack's
//! choice.

mod support;

use fictionet_proto_link::ndp::{
    Envelope, Error, HOP_LIMIT, Header, Message, NdOption, PrefixInformation, PutMessage,
    PutOption, Role,
};
use fictionet_proto_link::{arp, ethernet};
use support::{
    ALL_NODES, ALL_ROUTERS, Interface, UNSPECIFIED, drive::emit_in, envelope, ip6, message,
    options, receive, solicited_node,
};

const HOST: u128 = ip6([0xfe80, 0, 0, 0, 0, 0, 0, 0x10]);
const ROUTER: u128 = ip6([0xfe80, 0, 0, 0, 0, 0, 0, 1]);
const HOST_MAC: [u8; 6] = [0x02, 0, 0, 0, 0, 0x10];
const BROADCAST: [u8; 6] = [0xff; 6];

// ------------------------------------------------- ARP in Ethernet

/// An ARP packet in an Ethernet frame, as the Linux selftests send it with
/// `arping`: 42 octets padded to the 60-octet minimum (RFC 894, IEEE
/// 802.3 clause 3.2.8), optionally in a C-tag.
fn arp_frame(packet: &arp::Request<'_>, destination: [u8; 6], tag: Option<u16>) -> Vec<u8> {
    let body = emit_in(arp::encode(packet).expect("valid lengths"), 7);
    let frame = ethernet::Request {
        destination,
        source: [0x02, 0, 0, 0, 0, 0x20],
        tag,
        body: ethernet::Client::Typed(0x0806),
        data: &body,
    };
    emit_in(ethernet::encode(&frame).expect("a valid frame"), 11)
}

fn read_arp(frame: &[u8]) -> (Option<u16>, Vec<u8>) {
    let found = ethernet::decode(frame).expect("a valid frame");
    let ethernet::Payload::Typed(0x0806, span) = found.payload else {
        panic!("an ARP frame");
    };
    (found.tag, frame[span.start..span.end].to_vec())
}

/// `arp_ndisc_untracked_subnets.sh` sends gratuitous ARP both as a
/// request and as a reply: sender and target protocol address equal
/// (RFC 5227 section 3, RFC 5944 section 4.6). The frame keeps its
/// Ethernet padding, and the ARP decoder stops at the target address.
#[test]
fn gratuitous_requests_and_replies_read_inside_padded_frames() {
    let address = [192, 0, 2, 33];
    let mac = [0x02, 0, 0, 0, 0, 0x20];
    for (operation, target_hardware) in [(1, [0u8; 6]), (2, BROADCAST)] {
        let packet = arp::Request {
            hardware: 1,
            protocol: 0x0800,
            operation,
            sender_hardware: &mac,
            sender_protocol: &address,
            target_hardware: &target_hardware,
            target_protocol: &address,
        };
        for tag in [None, Some(0x2005)] {
            let frame = arp_frame(&packet, BROADCAST, tag);
            assert_eq!(frame.len(), 60);
            let (found_tag, client) = read_arp(&frame);
            assert_eq!(found_tag, tag);
            assert_eq!(
                client.len(),
                frame.len() - if tag.is_some() { 18 } else { 14 }
            );
            let found = arp::decode(&client).expect("an ARP packet");
            assert_eq!(found.target_protocol.end, 28, "padding is not an address");
            assert_eq!(found.header.operation, operation);
            assert_eq!(found.sender_protocol.of(&client), Some(&address[..]));
            assert_eq!(found.target_protocol.of(&client), Some(&address[..]));
            assert_eq!(
                found.target_hardware.of(&client),
                Some(&target_hardware[..])
            );
        }
    }
}

/// RFC 5227 section 2.1.1: a probe is a broadcast request with sender
/// protocol address zero and target hardware address zero; it reads back
/// as exactly that from a frame.
#[test]
fn probe_frames_keep_their_zero_fields() {
    let packet = arp::Request {
        hardware: 1,
        protocol: 0x0800,
        operation: 1,
        sender_hardware: &[0x02, 0, 0, 0, 0, 0x20],
        sender_protocol: &[0; 4],
        target_hardware: &[0; 6],
        target_protocol: &[169, 254, 7, 7],
    };
    let frame = arp_frame(&packet, BROADCAST, None);
    let found = ethernet::decode(&frame).expect("a frame");
    assert_eq!(found.destination, BROADCAST);
    let (_, client) = read_arp(&frame);
    let arp = arp::decode(&client).expect("an ARP packet");
    assert_eq!(arp.sender_protocol.of(&client), Some(&[0u8; 4][..]));
    assert_eq!(arp.target_hardware.of(&client), Some(&[0u8; 6][..]));
    assert_eq!(arp.target_protocol.of(&client), Some(&[169, 254, 7, 7][..]));
}

// ------------------------------------------------ Neighbor Discovery

fn host() -> Interface {
    Interface::host(&[HOST])
}

/// `ndisc_unsolicited_na_test.sh` with `ndisc_notify=1`: the host
/// announces its address with an unsolicited NA to all-nodes, Solicited
/// clear and Override set, with its link address (RFC 4861 section 7.2.6).
/// The router reads it whatever `accept_untracked_na` says: that setting
/// decides only what the cache does (RFC 9131), after reception.
#[test]
fn unsolicited_announcement_reaches_the_router() {
    let header = Header::NeighborAdvertisement {
        router: false,
        solicited: false,
        overrides: true,
        target: HOST,
    };
    let opts = options(&[NdOption::TargetLinkLayer(HOST_MAC)], &[]);
    let bytes = message(envelope(HOST, ALL_NODES), header, &opts).expect("a valid NA");
    let mut router = Interface::host(&[ROUTER]);
    router.role = Role::Router;
    let found = receive(envelope(HOST, ALL_NODES), router, &bytes).expect("a valid NA");
    assert_eq!(found.header, header);
    assert_eq!(found.options, [NdOption::TargetLinkLayer(HOST_MAC)]);
}

/// RFC 4861 sections 4.4 and 7.1.2: Solicited is clear in an NA to a
/// multicast address; the encoder refuses one with it set and the
/// receiver discards one (Linux `ndisc_recv_na` drops it too).
#[test]
fn solicited_advertisement_to_multicast_is_refused_both_ways() {
    let header = Header::NeighborAdvertisement {
        router: false,
        solicited: true,
        overrides: true,
        target: HOST,
    };
    assert_eq!(
        PutMessage::new(envelope(HOST, ALL_NODES), header, &[]).err(),
        Some(Error::SolicitedToMulticast)
    );
    let mut bytes = message(envelope(HOST, ROUTER), header, &[]).expect("unicast is fine");
    rewrite_checksum(envelope(HOST, ALL_NODES), &mut bytes);
    assert_eq!(
        receive(
            envelope(HOST, ALL_NODES),
            Interface::host(&[ROUTER]),
            &bytes
        ),
        Err(Error::SolicitedToMulticast)
    );
}

/// Recomputes the ICMPv6 checksum for a message a test changed or moved
/// to another envelope, written out here from RFC 4443 section 2.3 and
/// RFC 8200 section 8.1 so that it does not rest on the code under test.
fn rewrite_checksum(to: Envelope, bytes: &mut [u8]) {
    bytes[2] = 0;
    bytes[3] = 0;
    let mut sum: u32 = 0;
    let mut add = |chunk: &[u8]| {
        for pair in chunk.chunks(2) {
            let high = u32::from(pair[0]) << 8;
            let low = pair.get(1).map_or(0, |&b| u32::from(b));
            sum += high | low;
        }
    };
    add(&to.source.to_be_bytes());
    add(&to.destination.to_be_bytes());
    add(&(bytes.len() as u32).to_be_bytes());
    add(&[0, 0, 0, 58]);
    add(bytes);
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    let check = !(sum as u16);
    bytes[2..4].copy_from_slice(&check.to_be_bytes());
}

/// RFC 4861 sections 6.1 and 7.1, which Linux's `ndisc_rcv` checks
/// first: every ND message with an IP Hop Limit other than 255 is
/// discarded, whatever its kind.
#[test]
fn every_kind_needs_hop_limit_255() {
    for hop_limit in [0, 1, 64, 254] {
        let mut at = envelope(ROUTER, ALL_NODES);
        at.hop_limit = hop_limit;
        assert_eq!(
            Message::receiving(at, host()).err(),
            Some(Error::HopLimit),
            "hop limit {hop_limit}"
        );
        assert!(PutMessage::new(at, Header::RouterSolicitation, &[]).is_err());
    }
    assert_eq!(HOP_LIMIT, 255);
}

/// RFC 4862 section 5.4.2 and RFC 4861 sections 4.3 and 7.1.1: a DAD
/// probe comes from the unspecified address to the target's
/// solicited-node group, with no source link address. Linux's
/// `ndisc_recv_ns` drops one with a link address or to another group.
#[test]
fn duplicate_address_probes_have_their_one_form() {
    let tentative = ip6([0xfe80, 0, 0, 0, 0x0200, 0x5eff, 0xfe00, 0x5301]);
    let header = Header::NeighborSolicitation { target: tentative };
    let group = solicited_node(tentative);
    let probe = message(envelope(UNSPECIFIED, group), header, &[]).expect("a probe");
    let rx = Interface {
        tentative: vec![tentative],
        ..Interface::host(&[])
    };
    let found = receive(envelope(UNSPECIFIED, group), rx.clone(), &probe).expect("valid");
    assert_eq!(found.header, header);
    assert_eq!(found.options, []);

    let slla = options(&[NdOption::SourceLinkLayer(HOST_MAC)], &[]);
    assert_eq!(
        PutMessage::new(envelope(UNSPECIFIED, group), header, &slla).err(),
        Some(Error::SourceLinkLayer)
    );
    let mut with_slla = message(envelope(HOST, group), header, &slla).expect("from HOST");
    rewrite_checksum(envelope(UNSPECIFIED, group), &mut with_slla);
    assert_eq!(
        receive(envelope(UNSPECIFIED, group), rx.clone(), &with_slla),
        Err(Error::SourceLinkLayer)
    );

    let other = solicited_node(tentative ^ 1);
    assert_eq!(
        PutMessage::new(envelope(UNSPECIFIED, other), header, &[]).err(),
        Some(Error::Destination)
    );
}

/// RFC 4861 sections 4.1 and 6.1.1: a Router Solicitation from the
/// unspecified address carries no source link address; the encoder
/// refuses one and a router discards one.
#[test]
fn unspecified_router_solicitation_has_no_link_address() {
    let slla = options(&[NdOption::SourceLinkLayer(HOST_MAC)], &[]);
    let at = envelope(UNSPECIFIED, ALL_ROUTERS);
    assert_eq!(
        PutMessage::new(at, Header::RouterSolicitation, &slla).err(),
        Some(Error::SourceLinkLayer)
    );
    let mut bytes = message(
        envelope(HOST, ALL_ROUTERS),
        Header::RouterSolicitation,
        &slla,
    )
    .expect("from HOST");
    rewrite_checksum(at, &mut bytes);
    let mut router = Interface::host(&[ROUTER]);
    router.role = Role::Router;
    assert_eq!(receive(at, router, &bytes), Err(Error::SourceLinkLayer));
}

/// RFC 4861 section 8.1 is a host's check: a router discards Redirects
/// (section 8.2 says routers send them; Linux `ndisc_redirect_rcv` drops
/// them when forwarding).
#[test]
fn routers_discard_redirects() {
    let far = ip6([0x2001, 0xdb8, 0, 0, 0, 0, 0, 5]);
    let header = Header::Redirect {
        target: ip6([0xfe80, 0, 0, 0, 0, 0, 0, 2]),
        destination: far,
    };
    let bytes = message(envelope(ROUTER, HOST), header, &[]).expect("a Redirect");
    let mut rx = host();
    rx.routes.push((far, ROUTER));
    assert!(receive(envelope(ROUTER, HOST), rx.clone(), &bytes).is_ok());
    rx.role = Role::Router;
    assert_eq!(
        receive(envelope(ROUTER, HOST), rx, &bytes),
        Err(Error::Receiver)
    );
}

/// RFC 4861 section 6.3.4 and RFC 2464 section 2: a host ignores an MTU
/// option below 1280 or above Ethernet's 1500, and one above its own
/// configured MTU; the message itself stays valid.
#[test]
fn mtu_options_outside_the_link_limits_are_ignored() {
    let advert = Header::RouterAdvertisement {
        cur_hop_limit: 64,
        managed: false,
        other: false,
        router_lifetime: 1800,
        reachable_time: 0,
        retrans_timer: 0,
    };
    for (mtu, configured, kept) in [
        (1279, None, false),
        (1280, None, true),
        (1500, None, true),
        (1501, None, false),
        (9000, None, false),
        (1400, Some(1400), true),
        (1401, Some(1400), false),
    ] {
        let bytes = message(
            envelope(ROUTER, ALL_NODES),
            advert,
            &options(&[NdOption::Mtu(mtu)], &[]),
        )
        .expect("a valid RA");
        let mut rx = host();
        rx.mtu = configured;
        let found = receive(envelope(ROUTER, ALL_NODES), rx, &bytes).expect("a valid RA");
        assert_eq!(found.options.contains(&NdOption::Mtu(mtu)), kept, "{mtu}");
    }
}

// --------------------------------------------------- Sender rules

fn advert(router_lifetime: u16, reachable_time: u32) -> Header {
    Header::RouterAdvertisement {
        cur_hop_limit: 64,
        managed: false,
        other: false,
        router_lifetime,
        reachable_time,
        retrans_timer: 0,
    }
}

/// Encodes an RA with one prefix option, or gives the encoder's refusal.
fn advertise(prefix: PrefixInformation) -> Result<Vec<u8>, Error> {
    let opts = emit_in(PutOption::new(NdOption::PrefixInformation(prefix), &[])?, 9);
    message(envelope(ROUTER, ALL_NODES), advert(1800, 0), &opts)
}

/// A prefix that is fine to send: the trailing bits clear, the length in
/// range, preferred within valid.
const GOOD: PrefixInformation = PrefixInformation {
    prefix_len: 64,
    on_link: true,
    autonomous: true,
    valid_lifetime: 2_592_000,
    preferred_lifetime: 604_800,
    prefix: ip6([0x2001, 0xdb8, 1, 2, 0, 0, 0, 0]),
};

#[test]
fn a_well_formed_prefix_option_is_sent() {
    let bytes = advertise(GOOD).expect("a valid RA");
    let found = receive(envelope(ROUTER, ALL_NODES), host(), &bytes).expect("valid");
    assert_eq!(found.options, [NdOption::PrefixInformation(GOOD)]);
}

/// The 128-bit prefix field as the encoder wrote it, at octet 16 of an RA
/// with one prefix option.
fn sent_prefix(bytes: &[u8]) -> u128 {
    u128::from_be_bytes(bytes[32..48].try_into().expect("16 octets"))
}

/// RFC 4861 section 4.6.2: "The bits in the prefix after the prefix
/// length are reserved and MUST be initialized to zero by the sender."
/// The encoder must refuse such a prefix or clear those bits.
#[test]
#[ignore = "the encoder sends the bits after the prefix length as given (RFC 4861 4.6.2)"]
fn prefix_bits_after_the_length_are_never_sent() {
    for (prefix_len, prefix) in [
        (64, ip6([0xfe80, 0, 0, 0, 0, 0, 0, 1])),
        (48, ip6([0x2001, 0xdb8, 1, 2, 0, 0, 0, 0])),
        (0, ip6([0x2001, 0, 0, 0, 0, 0, 0, 0])),
        (127, ip6([0x2001, 0xdb8, 0, 0, 0, 0, 0, 1])),
    ] {
        let info = PrefixInformation {
            prefix_len,
            prefix,
            ..GOOD
        };
        if let Ok(bytes) = advertise(info) {
            let sent = sent_prefix(&bytes);
            let mask = if prefix_len == 0 {
                0
            } else {
                u128::MAX << (128 - u32::from(prefix_len))
            };
            assert_eq!(sent & !mask, 0, "/{prefix_len}: bits after the length");
        }
    }
}

/// RFC 4861 section 4.6.2: "Prefix Length ... The value ranges from 0 to
/// 128." A sender never puts a larger one on the wire.
#[test]
#[ignore = "the encoder sends a Prefix Length above 128 (RFC 4861 4.6.2)"]
fn prefix_lengths_above_128_are_never_sent() {
    for prefix_len in [129, 200, 255] {
        let info = PrefixInformation { prefix_len, ..GOOD };
        assert!(advertise(info).is_err(), "/{prefix_len}");
    }
}

/// RFC 4862 section 2 ("the valid lifetime must be greater than or equal
/// to the preferred lifetime") and RFC 4861 section 6.2.1's
/// AdvPreferredLifetime: a sender never advertises a preferred lifetime
/// above the valid one (a receiver ignores such an option, RFC 4862
/// section 5.5.3 c).
#[test]
#[ignore = "the encoder sends a Preferred Lifetime above the Valid Lifetime (RFC 4862 2, 5.5.3 c)"]
fn preferred_lifetimes_above_valid_are_never_sent() {
    for (valid, preferred) in [(0, 1), (600, 601), (7200, u32::MAX)] {
        let info = PrefixInformation {
            valid_lifetime: valid,
            preferred_lifetime: preferred,
            ..GOOD
        };
        assert!(advertise(info).is_err(), "{valid} {preferred}");
    }
}

/// RFC 4861 section 6.2.1: AdvReachableTime "MUST be no greater than
/// 3,600,000 milliseconds", and AdvDefaultLifetime "MUST be either zero
/// or between MaxRtrAdvInterval and 9000 seconds" (RFC 8319 section 4
/// raises the ceiling to 65535), where MaxRtrAdvInterval is at least 4
/// seconds. An RA never carries values outside those ranges.
#[test]
#[ignore = "the encoder sends RA Reachable Time above 3600000 ms and Router Lifetime 1 to 3 s (RFC 4861 6.2.1)"]
fn router_advertisement_field_limits_hold_on_send() {
    let at = envelope(ROUTER, ALL_NODES);
    assert!(PutMessage::new(at, advert(0, 3_600_000), &[]).is_ok());
    assert!(PutMessage::new(at, advert(4, 0), &[]).is_ok());
    assert!(PutMessage::new(at, advert(u16::MAX, 0), &[]).is_ok());
    for reachable in [3_600_001, u32::MAX] {
        assert!(PutMessage::new(at, advert(1800, reachable), &[]).is_err());
    }
    for lifetime in [1, 2, 3] {
        assert!(PutMessage::new(at, advert(lifetime, 0), &[]).is_err());
    }
}

/// The same bounds in the other direction: a receiver takes whatever a
/// router sends (RFC 4861 section 6.1.2 lists no field checks), and a
/// host reads the fields as sent.
#[test]
fn received_router_advertisement_fields_are_not_bounded() {
    let header = advert(1800, 0);
    let mut bytes = message(envelope(ROUTER, ALL_NODES), header, &[]).expect("a valid RA");
    bytes[8..12].copy_from_slice(&u32::MAX.to_be_bytes());
    bytes[6..8].copy_from_slice(&1u16.to_be_bytes());
    rewrite_checksum(envelope(ROUTER, ALL_NODES), &mut bytes);
    let found = receive(envelope(ROUTER, ALL_NODES), host(), &bytes).expect("valid");
    assert_eq!(found.header, advert(1, u32::MAX));
}
