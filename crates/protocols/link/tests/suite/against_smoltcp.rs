//! Differential tests against smoltcp 0.14's wire code: its ARP, Ethernet,
//! NDISC and NDISC option tests, ported as scenarios, and corpora that
//! both decoders read. Where the standard fixes every byte (RFC 826
//! packets, ND messages given their fields and options) the bytes are
//! compared; elsewhere the checks are the fields the standard defines and
//! accept or reject.

use crate::support;

use fictionet_codec::parse::Span;
use fictionet_proto_link::ndp::{Error, Header, NdOption, PrefixInformation, ReceiverView, Role};
use fictionet_proto_link::{arp, ethernet, ndp};
use smoltcp::phy::ChecksumCapabilities;
use smoltcp::time::Duration;
use smoltcp::wire::{
    ArpOperation, ArpPacket, ArpRepr, EthernetAddress, EthernetFrame, EthernetProtocol,
    EthernetRepr, Icmpv6Packet, Icmpv6Repr, Ipv4Address, Ipv6Address, NdiscNeighborFlags,
    NdiscPrefixInfoFlags, NdiscPrefixInformation, NdiscRepr, NdiscRouterFlags, RawHardwareAddress,
};
use support::{
    ALL_NODES, ALL_ROUTERS, Draws, Interface, UNSPECIFIED, drive::emit_in, envelope, ip6, message,
    options, peer_message, receive, solicited_node,
};

fn v6(address: u128) -> Ipv6Address {
    Ipv6Address::from(address)
}

fn lladdr(mac: [u8; 6]) -> RawHardwareAddress {
    EthernetAddress(mac).into()
}

// ---------------------------------------------------------------- ARP

/// smoltcp's `wire::arp` test packet: an Ethernet/IPv4 request.
const ARP_BYTES: [u8; 28] = [
    0x00, 0x01, 0x08, 0x00, 0x06, 0x04, 0x00, 0x01, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x21, 0x22,
    0x23, 0x24, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x41, 0x42, 0x43, 0x44,
];

#[test]
fn arp_reference_packet_decodes_to_its_fields() {
    let found = arp::decode(&ARP_BYTES).expect("RFC 826 packet");
    assert_eq!(found.header.hardware.get(), 1);
    assert_eq!(found.header.protocol.get(), 0x0800);
    assert_eq!(found.header.hardware_len, 6);
    assert_eq!(found.header.protocol_len, 4);
    assert_eq!(found.header.operation.get(), 1);
    assert_eq!(
        found.sender_hardware.of(&ARP_BYTES),
        Some(&[0x11, 0x12, 0x13, 0x14, 0x15, 0x16][..])
    );
    assert_eq!(
        found.sender_protocol.of(&ARP_BYTES),
        Some(&[0x21, 0x22, 0x23, 0x24][..])
    );
    assert_eq!(
        found.target_hardware.of(&ARP_BYTES),
        Some(&[0x31, 0x32, 0x33, 0x34, 0x35, 0x36][..])
    );
    assert_eq!(
        found.target_protocol.of(&ARP_BYTES),
        Some(&[0x41, 0x42, 0x43, 0x44][..])
    );
}

/// RFC 826's packet format leaves no choice once the fields are given, so
/// the bytes of both encoders are the same.
#[test]
fn arp_encoding_is_the_reference_encoding() {
    let request = arp::Request {
        hardware: 1,
        protocol: 0x0800,
        operation: 1,
        sender_hardware: &[0x11, 0x12, 0x13, 0x14, 0x15, 0x16],
        sender_protocol: &[0x21, 0x22, 0x23, 0x24],
        target_hardware: &[0x31, 0x32, 0x33, 0x34, 0x35, 0x36],
        target_protocol: &[0x41, 0x42, 0x43, 0x44],
    };
    let ours = emit_in(arp::encode(&request).expect("valid lengths"), 1);
    assert_eq!(ours, ARP_BYTES);

    let repr = ArpRepr::EthernetIpv4 {
        operation: ArpOperation::Request,
        source_hardware_addr: EthernetAddress([0x11, 0x12, 0x13, 0x14, 0x15, 0x16]),
        source_protocol_addr: Ipv4Address::new(0x21, 0x22, 0x23, 0x24),
        target_hardware_addr: EthernetAddress([0x31, 0x32, 0x33, 0x34, 0x35, 0x36]),
        target_protocol_addr: Ipv4Address::new(0x41, 0x42, 0x43, 0x44),
    };
    let mut theirs = vec![0xa5; repr.buffer_len()];
    repr.emit(&mut ArpPacket::new_unchecked(&mut theirs));
    assert_eq!(theirs, ours);
}

/// Both decoders accept exactly the buffers that hold the eight fixed
/// octets and the four addresses the length fields announce, for any
/// hardware and protocol lengths, and find the same addresses.
#[test]
fn arp_accepts_and_rejects_the_same_buffers() {
    let mut draws = Draws(0x0a2b_3c4d_5e6f_7081);
    let mut compared = 0;
    for hln in [0u8, 1, 6, 8, 16, 255] {
        for pln in [0u8, 1, 4, 16, 255] {
            let end = 8 + 2 * usize::from(hln) + 2 * usize::from(pln);
            for len in (0..=end + 20).filter(|len| *len < 12 || len.abs_diff(end) < 6) {
                let mut bytes: Vec<u8> = (0..len).map(|_| draws.next() as u8).collect();
                if len >= 6 {
                    bytes[4] = hln;
                    bytes[5] = pln;
                }
                let ours = arp::decode(&bytes);
                let theirs = ArpPacket::new_checked(&bytes[..]);
                assert_eq!(
                    ours.is_ok(),
                    theirs.is_ok(),
                    "hln {hln} pln {pln} len {len}"
                );
                if let (Ok(found), Ok(packet)) = (ours, theirs) {
                    assert_eq!(found.header.operation.get(), u16::from(packet.operation()));
                    assert_eq!(
                        found.sender_hardware.of(&bytes),
                        Some(packet.source_hardware_addr())
                    );
                    assert_eq!(
                        found.sender_protocol.of(&bytes),
                        Some(packet.source_protocol_addr())
                    );
                    assert_eq!(
                        found.target_hardware.of(&bytes),
                        Some(packet.target_hardware_addr())
                    );
                    assert_eq!(
                        found.target_protocol.of(&bytes),
                        Some(packet.target_protocol_addr())
                    );
                    compared += 1;
                }
            }
        }
    }
    assert!(compared > 100, "the corpus reaches accepted packets");
}

/// RFC 5227 section 2.1.1 probes (sender IP zero, target hardware zero)
/// and section 2.3 announcements (sender IP equal to target IP), both
/// requests, as smoltcp's parser reads our encoding of them.
#[test]
fn arp_probes_and_announcements_read_back_in_the_reference() {
    let mac = [0x02, 0, 0, 0, 0, 7];
    let address = [192, 0, 2, 7];
    let probe = arp::Request {
        hardware: 1,
        protocol: 0x0800,
        operation: 1,
        sender_hardware: &mac,
        sender_protocol: &[0; 4],
        target_hardware: &[0; 6],
        target_protocol: &address,
    };
    let announcement = arp::Request {
        sender_protocol: &address,
        ..probe
    };
    for (request, sender) in [(&probe, [0; 4]), (&announcement, address)] {
        let bytes = emit_in(arp::encode(request).expect("valid lengths"), 4);
        let repr = ArpRepr::parse(&ArpPacket::new_checked(&bytes[..]).expect("RFC 826 length"))
            .expect("an Ethernet/IPv4 packet");
        let ArpRepr::EthernetIpv4 {
            operation,
            source_hardware_addr,
            source_protocol_addr,
            target_hardware_addr,
            target_protocol_addr,
        } = repr
        else {
            panic!("an Ethernet/IPv4 packet");
        };
        assert_eq!(operation, ArpOperation::Request);
        assert_eq!(source_hardware_addr, EthernetAddress(mac));
        assert_eq!(source_protocol_addr, Ipv4Address::from(sender));
        assert_eq!(target_hardware_addr, EthernetAddress([0; 6]));
        assert_eq!(target_protocol_addr, Ipv4Address::from(address));
    }
}

// ----------------------------------------------------------- Ethernet

/// smoltcp's `wire::ethernet` IPv4 test frame, 64 octets.
fn reference_ipv4_frame() -> Vec<u8> {
    let mut bytes = vec![0; 64];
    bytes[..14].copy_from_slice(&[
        0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x08, 0x00,
    ]);
    bytes[14] = 0xaa;
    bytes[63] = 0xff;
    bytes
}

/// smoltcp's `wire::ethernet` IPv6 test frame, 54 octets: a 40-octet IPv6
/// header with nothing after it and no Ethernet padding.
fn reference_ipv6_frame() -> Vec<u8> {
    let mut bytes = vec![
        0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x86, 0xdd, 0x60,
    ];
    bytes.resize(54, 0);
    bytes[22] = 0xfe;
    bytes[23] = 0x80;
    bytes[37] = 1;
    bytes[53] = 1;
    bytes
}

#[test]
fn ethernet_reference_ipv4_frame_decodes_to_its_fields() {
    let bytes = reference_ipv4_frame();
    let frame = ethernet::decode(&bytes).expect("a 64-octet typed frame");
    assert_eq!(frame.destination, [1, 2, 3, 4, 5, 6]);
    assert_eq!(frame.source, [0x11, 0x12, 0x13, 0x14, 0x15, 0x16]);
    assert_eq!(frame.tag, None);
    let ethernet::Payload::Typed(kind, span) = frame.payload else {
        panic!("EtherType 0x0800 is a type");
    };
    assert_eq!(kind, 0x0800);
    let theirs = EthernetFrame::new_checked(&bytes[..]).expect("a frame");
    assert_eq!(theirs.ethertype(), EthernetProtocol::Ipv4);
    assert_eq!(span.of(&bytes), Some(theirs.payload()));
}

/// smoltcp reads frames from 14 octets up. IEEE 802.3 clause 4.2.4.2.2
/// discards frames shorter than minFrameSize (60 octets without FCS), so
/// we refuse its unpadded 54-octet IPv6 frame and read it padded.
#[test]
fn ethernet_short_reference_frame_is_refused_until_padded() {
    let mut bytes = reference_ipv6_frame();
    assert!(EthernetFrame::new_checked(&bytes[..]).is_ok());
    assert!(matches!(
        ethernet::decode(&bytes),
        Err(ethernet::Error::TooShort)
    ));
    bytes.resize(60, 0);
    let frame = ethernet::decode(&bytes).expect("a padded typed frame");
    let ethernet::Payload::Typed(kind, span) = frame.payload else {
        panic!("EtherType 0x86dd is a type");
    };
    assert_eq!(kind, 0x86dd);
    assert_eq!(span.start, 14);
    assert_eq!(
        &bytes[span.start..span.start + 40],
        &reference_ipv6_frame()[14..]
    );
}

/// Our frames, for every client data size from none to the most an
/// untagged frame holds, read back in smoltcp with the same addresses,
/// EtherType and data; smoltcp's frames read back in ours the same way.
#[test]
fn ethernet_frames_cross_read() {
    let data: Vec<u8> = (0..1982u32).map(|i| (i * 7 + 3) as u8).collect();
    for size in 0..=1982 {
        for kind in [0x0800u16, 0x0806, 0x86dd, 0x88b5] {
            let request = ethernet::Request {
                destination: [0x33, 0x33, 0, 0, 0, 1],
                source: [0x02, 0, 0, 0, 0, 9],
                tag: None,
                body: ethernet::Client::Typed(kind),
                data: &data[..size],
            };
            let ours = emit_in(ethernet::encode(&request).expect("a valid frame"), 512);
            let theirs = EthernetFrame::new_checked(&ours[..]).expect("a frame");
            assert_eq!(theirs.dst_addr(), EthernetAddress(request.destination));
            assert_eq!(theirs.src_addr(), EthernetAddress(request.source));
            assert_eq!(u16::from(theirs.ethertype()), kind);
            assert_eq!(&theirs.payload()[..size], &data[..size]);

            let mut built = vec![0; 14 + size.max(46)];
            let repr = EthernetRepr {
                src_addr: EthernetAddress(request.source),
                dst_addr: EthernetAddress(request.destination),
                ethertype: EthernetProtocol::from(kind),
            };
            let mut frame = EthernetFrame::new_unchecked(&mut built[..]);
            repr.emit(&mut frame);
            frame.payload_mut()[..size].copy_from_slice(&data[..size]);
            let found = ethernet::decode(&built).expect("a minimum-size typed frame");
            assert_eq!(found.destination, request.destination);
            assert_eq!(found.source, request.source);
            let ethernet::Payload::Typed(found_kind, span) = found.payload else {
                panic!("a type");
            };
            assert_eq!(found_kind, kind);
            assert_eq!(&built[span.start..span.start + size], &data[..size]);
        }
    }
}

/// A corpus of frames of every length around the IEEE 802.3 limits with
/// Length/Type values around 1500 and 1536. Where we accept a typed frame,
/// smoltcp reads the same fields; where we refuse one, the reason is the
/// one IEEE 802.3 gives for that frame.
#[test]
fn ethernet_corpus_agrees_where_both_read_and_refusals_have_their_reason() {
    let mut draws = Draws(0x1357_9bdf_2468_ace0);
    let kinds = [
        0u16, 1, 45, 46, 47, 100, 1500, 1501, 1535, 1536, 0x0800, 0x86dd, 0xffff,
    ];
    let lengths = (0..80).chain(1490..1520).chain(1990..2000);
    for len in lengths {
        for kind in kinds {
            let mut bytes: Vec<u8> = (0..len).map(|_| draws.next() as u8).collect();
            if len >= 14 {
                bytes[12..14].copy_from_slice(&kind.to_be_bytes());
            }
            let ours = ethernet::decode(&bytes);
            let expected = if len < 60 {
                Some("short")
            } else if len > 1996 {
                Some("long")
            } else if (1501..1536).contains(&kind) {
                Some("undefined")
            } else if kind <= 1500 {
                let end = 14 + usize::from(kind);
                if end > len || (end < len && !(end < 60 && len == 60)) {
                    Some("mismatch")
                } else {
                    None
                }
            } else {
                None
            };
            match (&ours, expected) {
                (Err(ethernet::Error::TooShort), Some("short"))
                | (Err(ethernet::Error::TooLong), Some("long"))
                | (Err(ethernet::Error::UndefinedLengthType), Some("undefined"))
                | (Err(ethernet::Error::LengthMismatch), Some("mismatch")) => {}
                (Ok(_), None) => {}
                (found, wanted) => panic!("len {len} kind {kind}: {found:?}, IEEE says {wanted:?}"),
            }
            if let Ok(frame) = ours {
                let theirs = EthernetFrame::new_checked(&bytes[..]).expect("over 14 octets");
                assert_eq!(theirs.dst_addr(), EthernetAddress(frame.destination));
                assert_eq!(theirs.src_addr(), EthernetAddress(frame.source));
                match frame.payload {
                    ethernet::Payload::Typed(found, span) => {
                        assert_eq!(found, u16::from(theirs.ethertype()));
                        assert_eq!(span.of(&bytes), Some(theirs.payload()));
                    }
                    ethernet::Payload::Llc(span) => {
                        assert_eq!(usize::from(kind), span.len());
                        assert_eq!(span.start, 14);
                    }
                }
            }
        }
    }
}

// ---------------------------------------------------------------- NDP

const ADDR_1: u128 = ip6([0xfe80, 0, 0, 0, 0, 0, 0, 1]);
const ADDR_2: u128 = ip6([0xfe80, 0, 0, 0, 0, 0, 0, 2]);
const REMOTE_MAC: [u8; 6] = [0x52, 0x54, 0x00, 0x12, 0x34, 0x56];

/// smoltcp's `wire::ndisc` Router Advertisement, from fe80::1 to fe80::2.
const ROUTER_ADVERT_BYTES: [u8; 24] = [
    0x86, 0x00, 0xa9, 0xde, 0x40, 0x80, 0x03, 0x84, 0x00, 0x00, 0x03, 0x84, 0x00, 0x00, 0x03, 0x84,
    0x01, 0x01, 0x52, 0x54, 0x00, 0x12, 0x34, 0x56,
];

const ADVERT: Header = Header::RouterAdvertisement {
    cur_hop_limit: 64,
    managed: true,
    other: false,
    router_lifetime: 900,
    reachable_time: 900,
    retrans_timer: 900,
};

#[test]
fn router_advertisement_reference_bytes_decode_to_its_fields() {
    let found = receive(
        envelope(ADDR_1, ADDR_2),
        Interface::host(&[ADDR_2]),
        &ROUTER_ADVERT_BYTES,
    )
    .expect("a valid RA");
    assert_eq!(found.header, ADVERT);
    assert_eq!(found.options, [NdOption::SourceLinkLayer(REMOTE_MAC)]);
}

/// RFC 4861 section 4.2 fixes every octet of an RA given its fields and
/// options (reserved bits zero), and RFC 4443 section 2.3 the checksum.
#[test]
fn router_advertisement_encoding_is_the_reference_encoding() {
    let opts = options(&[NdOption::SourceLinkLayer(REMOTE_MAC)], &[]);
    let ours = message(envelope(ADDR_1, ADDR_2), ADVERT, &opts).expect("a valid RA");
    assert_eq!(ours, ROUTER_ADVERT_BYTES);

    let repr = Icmpv6Repr::Ndisc(NdiscRepr::RouterAdvert {
        hop_limit: 64,
        flags: NdiscRouterFlags::MANAGED,
        router_lifetime: Duration::from_secs(900),
        reachable_time: Duration::from_millis(900),
        retrans_time: Duration::from_millis(900),
        lladdr: Some(lladdr(REMOTE_MAC)),
        mtu: None,
        prefix_info: None,
    });
    let mut theirs = vec![0x2a; repr.buffer_len()];
    repr.emit(
        &v6(ADDR_1),
        &v6(ADDR_2),
        &mut Icmpv6Packet::new_unchecked(&mut theirs[..]),
        &ChecksumCapabilities::default(),
    );
    assert_eq!(theirs, ours);
}

/// smoltcp's `wire::ndiscoption` prefix option: fe80::1/64, on-link and
/// autonomous, valid 900 s, preferred 1000 s.
const PREFIX_OPT_BYTES: [u8; 32] = [
    0x03, 0x04, 0x40, 0xc0, 0x00, 0x00, 0x03, 0x84, 0x00, 0x00, 0x03, 0xe8, 0x00, 0x00, 0x00, 0x00,
    0xfe, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01,
];

fn advert_with(options: &[u8]) -> Vec<u8> {
    // The header as the encoder writes it, then the options as given, with
    // the checksum put right. smoltcp's prefix option sets bits after the
    // prefix length and a preferred lifetime above the valid one, which our
    // encoder refuses to send (RFC 4861 section 4.6.2), so the peer's
    // octets are put on the wire as they are.
    peer_message(envelope(ADDR_1, ALL_NODES), ADVERT, options).expect("a valid RA header")
}

/// RFC 4861 section 6.3.4: a host silently ignores a link-local on-link
/// prefix. A router keeps it, with the bits after the prefix length
/// ignored (section 4.6.2), where smoltcp hands the raw prefix up.
#[test]
fn reference_prefix_option_is_ignored_by_hosts_and_masked_for_routers() {
    let bytes = advert_with(&PREFIX_OPT_BYTES);
    let host = receive(
        envelope(ADDR_1, ALL_NODES),
        Interface::host(&[ADDR_2]),
        &bytes,
    )
    .expect("a valid RA");
    assert_eq!(host.options, []);

    let mut router = Interface::host(&[ADDR_2]);
    router.role = Role::Router;
    let found = receive(envelope(ADDR_1, ALL_NODES), router, &bytes).expect("a valid RA");
    assert_eq!(
        found.options,
        [NdOption::PrefixInformation(PrefixInformation {
            prefix_len: 64,
            on_link: true,
            autonomous: true,
            valid_lifetime: 900,
            preferred_lifetime: 1000,
            prefix: ip6([0xfe80, 0, 0, 0, 0, 0, 0, 0]),
        })]
    );

    let theirs = Icmpv6Repr::parse(
        &v6(ADDR_1),
        &v6(ALL_NODES),
        &Icmpv6Packet::new_checked(&bytes[..]).expect("length"),
        &ChecksumCapabilities::default(),
    )
    .expect("smoltcp reads it");
    let Icmpv6Repr::Ndisc(NdiscRepr::RouterAdvert {
        prefix_info: Some(info),
        ..
    }) = theirs
    else {
        panic!("an RA with a prefix");
    };
    assert_eq!(info.prefix, v6(ADDR_1), "smoltcp keeps the reserved bits");
}

/// A global prefix reaches a host with its fields as smoltcp reads them.
#[test]
fn global_prefix_option_reads_the_same_in_both() {
    let info = PrefixInformation {
        prefix_len: 64,
        on_link: true,
        autonomous: true,
        valid_lifetime: 900,
        preferred_lifetime: 600,
        prefix: ip6([0x2001, 0xdb8, 1, 0, 0, 0, 0, 0]),
    };
    let bytes = advert_with(&options(&[NdOption::PrefixInformation(info)], &[]));
    let found = receive(
        envelope(ADDR_1, ALL_NODES),
        Interface::host(&[ADDR_2]),
        &bytes,
    )
    .expect("a valid RA");
    assert_eq!(found.options, [NdOption::PrefixInformation(info)]);
    let theirs = Icmpv6Repr::parse(
        &v6(ADDR_1),
        &v6(ALL_NODES),
        &Icmpv6Packet::new_checked(&bytes[..]).expect("length"),
        &ChecksumCapabilities::default(),
    )
    .expect("smoltcp reads it");
    assert_eq!(
        theirs,
        Icmpv6Repr::Ndisc(NdiscRepr::RouterAdvert {
            hop_limit: 64,
            flags: NdiscRouterFlags::MANAGED,
            router_lifetime: Duration::from_secs(900),
            reachable_time: Duration::from_millis(900),
            retrans_time: Duration::from_millis(900),
            lladdr: None,
            mtu: None,
            prefix_info: Some(NdiscPrefixInformation {
                prefix_len: 64,
                flags: NdiscPrefixInfoFlags::ON_LINK | NdiscPrefixInfoFlags::ADDRCONF,
                valid_lifetime: Duration::from_secs(900),
                preferred_lifetime: Duration::from_secs(600),
                prefix: v6(info.prefix),
            }),
        })
    );
}

/// smoltcp's MTU option test, 1500, in an RA to a host on Ethernet.
#[test]
fn reference_mtu_option_reaches_a_host() {
    let bytes = advert_with(&[0x05, 0x01, 0x00, 0x00, 0x00, 0x00, 0x05, 0xdc]);
    let found = receive(
        envelope(ADDR_1, ALL_NODES),
        Interface::host(&[ADDR_2]),
        &bytes,
    )
    .expect("a valid RA");
    assert_eq!(found.options, [NdOption::Mtu(1500)]);
}

/// smoltcp's short-option tests: a zero option length discards the
/// message (RFC 4861 section 4.6), and so does a prefix option of Length
/// 1 in an RA, which uses that option; smoltcp refuses both options.
#[test]
fn reference_short_options_discard_the_message() {
    let mut zero = advert_with(&[0x01, 0x01, 1, 2, 3, 4, 5, 6]);
    zero[17] = 0;
    fix_checksum(ADDR_1, ALL_NODES, &mut zero);
    assert_eq!(
        receive(
            envelope(ADDR_1, ALL_NODES),
            Interface::host(&[ADDR_2]),
            &zero
        ),
        Err(Error::OptionLength)
    );

    let mut short = advert_with(&[0x01, 0x01, 1, 2, 3, 4, 5, 6]);
    short[16] = 3;
    fix_checksum(ADDR_1, ALL_NODES, &mut short);
    assert_eq!(
        receive(
            envelope(ADDR_1, ALL_NODES),
            Interface::host(&[ADDR_2]),
            &short
        ),
        Err(Error::OptionLength)
    );
}

/// Writes the RFC 4443 section 2.3 checksum with smoltcp's code, for
/// messages a test changed after encoding.
fn fix_checksum(source: u128, destination: u128, bytes: &mut [u8]) {
    let mut packet = Icmpv6Packet::new_unchecked(bytes);
    packet.fill_checksum(&v6(source), &v6(destination));
}

/// smoltcp's Redirect round trip: the link address is a Target option.
#[test]
fn redirect_with_target_link_address_cross_reads() {
    let mut rx = Interface::host(&[ADDR_2]);
    rx.routes.push((ADDR_2, ADDR_1));
    let repr = Icmpv6Repr::Ndisc(NdiscRepr::Redirect {
        target_addr: v6(ADDR_1),
        dest_addr: v6(ADDR_2),
        lladdr: Some(lladdr(REMOTE_MAC)),
        redirected_hdr: None,
    });
    let mut theirs = vec![0; repr.buffer_len()];
    repr.emit(
        &v6(ADDR_1),
        &v6(ADDR_2),
        &mut Icmpv6Packet::new_unchecked(&mut theirs[..]),
        &ChecksumCapabilities::default(),
    );
    let header = Header::Redirect {
        target: ADDR_1,
        destination: ADDR_2,
    };
    let found = receive(envelope(ADDR_1, ADDR_2), rx, &theirs).expect("a valid Redirect");
    assert_eq!(found.header, header);
    assert_eq!(found.options, [NdOption::TargetLinkLayer(REMOTE_MAC)]);

    let ours = message(
        envelope(ADDR_1, ADDR_2),
        header,
        &options(&[NdOption::TargetLinkLayer(REMOTE_MAC)], &[]),
    )
    .expect("a valid Redirect");
    assert_eq!(ours, theirs, "RFC 4861 section 4.5 leaves no choice here");
}

const LOCAL: u128 = ip6([0xfdbe, 0, 0, 0, 0, 0, 0, 1]);
const REMOTE: u128 = ip6([0xfdbe, 0, 0, 0, 0, 0, 0, 2]);
const LOCAL_MAC: [u8; 6] = [0x02, 0x02, 0x02, 0x02, 0x02, 0x02];
const PEER_MAC: [u8; 6] = [0x52, 0x54, 0x00, 0x00, 0x00, 0x00];

/// smoltcp's `test_handle_valid_ndisc_request`: its Neighbor Solicitation
/// reaches the solicited host with the target and the source link
/// address, and is refused by an interface without the target (RFC 4861
/// section 7.2.3). The Neighbor Advertisement we would answer with reads
/// back in smoltcp with Solicited and Override set (section 7.2.4).
#[test]
fn reference_neighbor_solicitation_and_its_answer() {
    let solicit = Icmpv6Repr::Ndisc(NdiscRepr::NeighborSolicit {
        target_addr: v6(LOCAL),
        lladdr: Some(lladdr(PEER_MAC)),
    });
    let group = solicited_node(LOCAL);
    let mut bytes = vec![0; solicit.buffer_len()];
    solicit.emit(
        &v6(REMOTE),
        &v6(group),
        &mut Icmpv6Packet::new_unchecked(&mut bytes[..]),
        &ChecksumCapabilities::default(),
    );
    let found = receive(envelope(REMOTE, group), Interface::host(&[LOCAL]), &bytes)
        .expect("a valid NS for an assigned target");
    assert_eq!(found.header, Header::NeighborSolicitation { target: LOCAL });
    assert_eq!(found.options, [NdOption::SourceLinkLayer(PEER_MAC)]);
    assert_eq!(
        receive(envelope(REMOTE, group), Interface::host(&[REMOTE]), &bytes),
        Err(Error::Receiver)
    );

    let answer = Header::NeighborAdvertisement {
        router: false,
        solicited: true,
        overrides: true,
        target: LOCAL,
    };
    let ours = message(
        envelope(LOCAL, REMOTE),
        answer,
        &options(&[NdOption::TargetLinkLayer(LOCAL_MAC)], &[]),
    )
    .expect("a valid NA");
    let theirs = Icmpv6Repr::parse(
        &v6(LOCAL),
        &v6(REMOTE),
        &Icmpv6Packet::new_checked(&ours[..]).expect("length"),
        &ChecksumCapabilities::default(),
    )
    .expect("smoltcp reads it");
    assert_eq!(
        theirs,
        Icmpv6Repr::Ndisc(NdiscRepr::NeighborAdvert {
            flags: NdiscNeighborFlags::SOLICITED | NdiscNeighborFlags::OVERRIDE,
            target_addr: v6(LOCAL),
            lladdr: Some(lladdr(LOCAL_MAC)),
        })
    );

    // smoltcp answers with Override clear. RFC 4861 section 7.2.4 asks for
    // it set here, but a receiver accepts either value (section 7.1.2).
    let reference_answer = Icmpv6Repr::Ndisc(NdiscRepr::NeighborAdvert {
        flags: NdiscNeighborFlags::SOLICITED,
        target_addr: v6(LOCAL),
        lladdr: Some(lladdr(LOCAL_MAC)),
    });
    let mut theirs = vec![0; reference_answer.buffer_len()];
    reference_answer.emit(
        &v6(LOCAL),
        &v6(REMOTE),
        &mut Icmpv6Packet::new_unchecked(&mut theirs[..]),
        &ChecksumCapabilities::default(),
    );
    let found =
        receive(envelope(LOCAL, REMOTE), Interface::host(&[REMOTE]), &theirs).expect("a valid NA");
    assert_eq!(
        found.header,
        Header::NeighborAdvertisement {
            router: false,
            solicited: true,
            overrides: false,
            target: LOCAL,
        }
    );
    assert_eq!(found.options, [NdOption::TargetLinkLayer(LOCAL_MAC)]);
}

/// One valid message of each kind with the options the kind uses, from
/// the source to the destination RFC 4861 gives it.
struct Case {
    name: &'static str,
    source: u128,
    destination: u128,
    header: Header,
    options: Vec<NdOption>,
    rx: Interface,
}

fn cases() -> Vec<Case> {
    let mut router = Interface::host(&[ADDR_1]);
    router.role = Role::Router;
    let mut redirected = Interface::host(&[ADDR_2]);
    let far = ip6([0x2001, 0xdb8, 0, 0, 0, 0, 0, 0x99]);
    redirected.routes.push((far, ADDR_1));
    let prefix = PrefixInformation {
        prefix_len: 48,
        on_link: false,
        autonomous: true,
        valid_lifetime: u32::MAX,
        preferred_lifetime: 7200,
        prefix: ip6([0x2001, 0xdb8, 7, 0, 0, 0, 0, 0]),
    };
    vec![
        Case {
            name: "rs",
            source: ADDR_2,
            destination: ALL_ROUTERS,
            header: Header::RouterSolicitation,
            options: vec![NdOption::SourceLinkLayer(LOCAL_MAC)],
            rx: router.clone(),
        },
        Case {
            name: "rs from unspecified",
            source: UNSPECIFIED,
            destination: ALL_ROUTERS,
            header: Header::RouterSolicitation,
            options: vec![],
            rx: router,
        },
        Case {
            name: "ra",
            source: ADDR_1,
            destination: ALL_NODES,
            header: Header::RouterAdvertisement {
                cur_hop_limit: 0,
                managed: false,
                other: true,
                router_lifetime: 1800,
                reachable_time: 30_000,
                retrans_timer: 1000,
            },
            options: vec![
                NdOption::SourceLinkLayer(REMOTE_MAC),
                NdOption::Mtu(1500),
                NdOption::PrefixInformation(prefix),
            ],
            rx: Interface::host(&[ADDR_2]),
        },
        Case {
            name: "ns",
            source: ADDR_1,
            destination: solicited_node(ADDR_2),
            header: Header::NeighborSolicitation { target: ADDR_2 },
            options: vec![NdOption::SourceLinkLayer(REMOTE_MAC)],
            rx: Interface::host(&[ADDR_2]),
        },
        Case {
            name: "ns unicast probe",
            source: ADDR_1,
            destination: ADDR_2,
            header: Header::NeighborSolicitation { target: ADDR_2 },
            options: vec![],
            rx: Interface::host(&[ADDR_2]),
        },
        Case {
            name: "ns duplicate address detection",
            source: UNSPECIFIED,
            destination: solicited_node(ADDR_2),
            header: Header::NeighborSolicitation { target: ADDR_2 },
            options: vec![],
            rx: Interface {
                tentative: vec![ADDR_2],
                ..Interface::host(&[])
            },
        },
        Case {
            name: "na solicited",
            source: ADDR_1,
            destination: ADDR_2,
            header: Header::NeighborAdvertisement {
                router: true,
                solicited: true,
                overrides: true,
                target: ADDR_1,
            },
            options: vec![NdOption::TargetLinkLayer(REMOTE_MAC)],
            rx: Interface::host(&[ADDR_2]),
        },
        Case {
            name: "na unsolicited",
            source: ADDR_1,
            destination: ALL_NODES,
            header: Header::NeighborAdvertisement {
                router: false,
                solicited: false,
                overrides: true,
                target: ADDR_1,
            },
            options: vec![NdOption::TargetLinkLayer(REMOTE_MAC)],
            rx: Interface::host(&[ADDR_2]),
        },
        Case {
            name: "redirect",
            source: ADDR_1,
            destination: ADDR_2,
            header: Header::Redirect {
                target: ip6([0xfe80, 0, 0, 0, 0, 0, 0, 3]),
                destination: far,
            },
            options: vec![NdOption::TargetLinkLayer(REMOTE_MAC)],
            rx: redirected,
        },
    ]
}

/// What smoltcp's representation says about a message, in our terms.
fn from_reference(repr: &Icmpv6Repr) -> (Header, Vec<NdOption>) {
    let mac = |raw: &Option<RawHardwareAddress>, source: bool| {
        raw.map(|raw| {
            let bytes: [u8; 6] = raw.as_bytes().try_into().expect("an Ethernet address");
            if source {
                NdOption::SourceLinkLayer(bytes)
            } else {
                NdOption::TargetLinkLayer(bytes)
            }
        })
    };
    let Icmpv6Repr::Ndisc(ndisc) = repr else {
        panic!("an ND message");
    };
    match *ndisc {
        NdiscRepr::RouterSolicit { lladdr } => (
            Header::RouterSolicitation,
            mac(&lladdr, true).into_iter().collect(),
        ),
        NdiscRepr::RouterAdvert {
            hop_limit,
            flags,
            router_lifetime,
            reachable_time,
            retrans_time,
            lladdr,
            mtu,
            prefix_info,
        } => {
            let mut options: Vec<NdOption> = mac(&lladdr, true).into_iter().collect();
            options.extend(mtu.map(NdOption::Mtu));
            options.extend(prefix_info.map(|info| {
                NdOption::PrefixInformation(PrefixInformation {
                    prefix_len: info.prefix_len,
                    on_link: info.flags.contains(NdiscPrefixInfoFlags::ON_LINK),
                    autonomous: info.flags.contains(NdiscPrefixInfoFlags::ADDRCONF),
                    valid_lifetime: info.valid_lifetime.secs() as u32,
                    preferred_lifetime: info.preferred_lifetime.secs() as u32,
                    prefix: u128::from(info.prefix),
                })
            }));
            (
                Header::RouterAdvertisement {
                    cur_hop_limit: hop_limit,
                    managed: flags.contains(NdiscRouterFlags::MANAGED),
                    other: flags.contains(NdiscRouterFlags::OTHER),
                    router_lifetime: router_lifetime.secs() as u16,
                    reachable_time: reachable_time.total_millis() as u32,
                    retrans_timer: retrans_time.total_millis() as u32,
                },
                options,
            )
        }
        NdiscRepr::NeighborSolicit {
            target_addr,
            lladdr,
        } => (
            Header::NeighborSolicitation {
                target: u128::from(target_addr),
            },
            mac(&lladdr, true).into_iter().collect(),
        ),
        NdiscRepr::NeighborAdvert {
            flags,
            target_addr,
            lladdr,
        } => (
            Header::NeighborAdvertisement {
                router: flags.contains(NdiscNeighborFlags::ROUTER),
                solicited: flags.contains(NdiscNeighborFlags::SOLICITED),
                overrides: flags.contains(NdiscNeighborFlags::OVERRIDE),
                target: u128::from(target_addr),
            },
            mac(&lladdr, false).into_iter().collect(),
        ),
        NdiscRepr::Redirect {
            target_addr,
            dest_addr,
            lladdr,
            ..
        } => (
            Header::Redirect {
                target: u128::from(target_addr),
                destination: u128::from(dest_addr),
            },
            mac(&lladdr, false).into_iter().collect(),
        ),
    }
}

fn sorted(mut options: Vec<NdOption>) -> Vec<NdOption> {
    options.sort_by_key(|option| format!("{option:?}"));
    options
}

/// Each case encoded by us reads back in smoltcp, checksum checked, with
/// the same fields and options.
#[test]
fn our_messages_read_back_in_the_reference() {
    for case in cases() {
        let bytes = message(
            envelope(case.source, case.destination),
            case.header,
            &options(&case.options, &[]),
        )
        .unwrap_or_else(|error| panic!("{}: {error:?}", case.name));
        let packet = Icmpv6Packet::new_checked(&bytes[..]).expect("length");
        assert!(
            packet.verify_checksum(&v6(case.source), &v6(case.destination)),
            "{}",
            case.name
        );
        let repr = Icmpv6Repr::parse(
            &v6(case.source),
            &v6(case.destination),
            &packet,
            &ChecksumCapabilities::default(),
        )
        .unwrap_or_else(|_| panic!("{}: smoltcp reads it", case.name));
        let (header, found) = from_reference(&repr);
        assert_eq!(header, case.header, "{}", case.name);
        assert_eq!(sorted(found), sorted(case.options.clone()), "{}", case.name);

        let ours = receive(envelope(case.source, case.destination), case.rx, &bytes)
            .unwrap_or_else(|error| panic!("{}: {error:?}", case.name));
        assert_eq!(ours.header, case.header, "{}", case.name);
        assert_eq!(sorted(ours.options), sorted(case.options), "{}", case.name);
    }
}

/// Each case encoded by smoltcp reads in our receiver with the same
/// fields and options.
#[test]
fn reference_messages_read_in_ours() {
    for case in cases() {
        // smoltcp's representation of the case, from our encoding of it.
        let source = message(
            envelope(case.source, case.destination),
            case.header,
            &options(&case.options, &[]),
        )
        .expect("a valid message");
        let repr = Icmpv6Repr::parse(
            &v6(case.source),
            &v6(case.destination),
            &Icmpv6Packet::new_checked(&source[..]).expect("length"),
            &ChecksumCapabilities::default(),
        )
        .expect("smoltcp reads it");
        let mut bytes = vec![0x5a; repr.buffer_len()];
        repr.emit(
            &v6(case.source),
            &v6(case.destination),
            &mut Icmpv6Packet::new_unchecked(&mut bytes[..]),
            &ChecksumCapabilities::default(),
        );
        let ours = receive(envelope(case.source, case.destination), case.rx, &bytes)
            .unwrap_or_else(|error| panic!("{}: {error:?}", case.name));
        assert_eq!(ours.header, case.header, "{}", case.name);
        assert_eq!(sorted(ours.options), sorted(case.options), "{}", case.name);
    }
}

/// Every single-bit change to a valid message makes both readers refuse
/// it: the RFC 4443 section 2.3 checksum catches each one.
#[test]
fn every_bit_flip_is_refused_by_both() {
    for case in cases() {
        let bytes = message(
            envelope(case.source, case.destination),
            case.header,
            &options(&case.options, &[]),
        )
        .expect("a valid message");
        for at in 0..bytes.len() {
            for bit in 0..8 {
                let mut changed = bytes.clone();
                changed[at] ^= 1 << bit;
                let ours = receive(
                    envelope(case.source, case.destination),
                    case.rx.clone(),
                    &changed,
                );
                assert!(ours.is_err(), "{} octet {at} bit {bit}", case.name);
                let packet = Icmpv6Packet::new_unchecked(&changed[..]);
                assert!(
                    !packet.verify_checksum(&v6(case.source), &v6(case.destination)),
                    "{} octet {at} bit {bit}",
                    case.name
                );
            }
        }
    }
}

/// Unknown options, and defined options a kind does not use, are skipped
/// by both readers (RFC 4861 sections 4.6 and 9) and the options around
/// them still arrive.
#[test]
fn unknown_and_unused_options_are_skipped_by_both() {
    let backing = [0x77; 22];
    let mut extra = options(
        &[NdOption::Unknown {
            kind: 200,
            data: Span { start: 0, end: 22 },
        }],
        &backing,
    );
    extra.extend(options(
        &[
            NdOption::Mtu(1400),
            NdOption::SourceLinkLayer(REMOTE_MAC),
            NdOption::TargetLinkLayer([2, 0, 0, 0, 0, 5]),
        ],
        &[],
    ));
    let header = Header::NeighborAdvertisement {
        router: false,
        solicited: true,
        overrides: false,
        target: ADDR_1,
    };
    let bytes = message(envelope(ADDR_1, ADDR_2), header, &extra).expect("a valid NA");
    let found =
        receive(envelope(ADDR_1, ADDR_2), Interface::host(&[ADDR_2]), &bytes).expect("a valid NA");
    assert_eq!(
        found.options,
        [NdOption::TargetLinkLayer([2, 0, 0, 0, 0, 5])]
    );
    let theirs = Icmpv6Repr::parse(
        &v6(ADDR_1),
        &v6(ADDR_2),
        &Icmpv6Packet::new_checked(&bytes[..]).expect("length"),
        &ChecksumCapabilities::default(),
    )
    .expect("smoltcp reads it");
    assert_eq!(
        from_reference(&theirs),
        (header, vec![NdOption::TargetLinkLayer([2, 0, 0, 0, 0, 5])])
    );
}

/// A mutation corpus over the valid cases: changed octets in the header
/// and the options, with the checksum then made right, so that the
/// readers' validity checks, not the checksum, decide. Whenever we accept
/// a message, smoltcp reads it with the same fields; and every message we
/// refuse breaks a rule of RFC 4861 sections 4.6, 6.1, 7.1, 7.2.3 or 8.1,
/// which the test checks for itself from the octets.
#[test]
fn mutation_corpus_agrees_with_the_reference_and_the_rfc() {
    let mut draws = Draws(0x9e37_79b9_7f4a_7c15);
    let mut accepted = 0;
    let mut refused = 0;
    let mut reference_discards = 0;
    for case in cases() {
        let base = message(
            envelope(case.source, case.destination),
            case.header,
            &options(&case.options, &[]),
        )
        .expect("a valid message");
        for _ in 0..4000 {
            let mut bytes = base.clone();
            for _ in 0..1 + draws.below(3) {
                let at = draws.below(bytes.len());
                if (2..4).contains(&at) {
                    continue;
                }
                bytes[at] = match draws.below(4) {
                    0 => 0,
                    1 => 0xff,
                    2 => bytes[at] ^ (1 << draws.below(8)),
                    _ => draws.next() as u8,
                };
            }
            fix_checksum(case.source, case.destination, &mut bytes);
            let ours = receive(
                envelope(case.source, case.destination),
                case.rx.clone(),
                &bytes,
            );
            match ours {
                Ok(found) => {
                    accepted += 1;
                    let theirs = Icmpv6Repr::parse(
                        &v6(case.source),
                        &v6(case.destination),
                        &Icmpv6Packet::new_checked(&bytes[..]).expect("length"),
                        &ChecksumCapabilities::default(),
                    );
                    match theirs {
                        Ok(repr) => {
                            let (header, _) = from_reference(&repr);
                            assert_eq!(header, found.header, "{}: {bytes:02x?}", case.name);
                        }
                        Err(_) => {
                            // smoltcp discards a whole message for a short
                            // Prefix Information or Redirected Header option,
                            // used or not; RFC 4861 sections 6.1, 7.1 and 8.1
                            // do not, and say unused ones are ignored.
                            assert!(
                                short_option_smoltcp_refuses(&bytes),
                                "{}: smoltcp refuses {bytes:02x?}",
                                case.name
                            );
                            reference_discards += 1;
                        }
                    }
                }
                Err(error) => {
                    refused += 1;
                    let rule = broken_rule(&case, &bytes);
                    assert!(
                        rule.is_some(),
                        "{}: refused with {error:?} but breaks no rule: {bytes:02x?}",
                        case.name
                    );
                }
            }
        }
    }
    assert!(accepted > 1000 && refused > 1000, "{accepted} {refused}");
    println!(
        "accepted {accepted}, refused {refused}, of which smoltcp discards {reference_discards}"
    );
}

/// Whether a message has a Prefix Information option under 4 units or a
/// Redirected Header option under 6, which smoltcp's option length check
/// refuses, discarding the message.
fn short_option_smoltcp_refuses(bytes: &[u8]) -> bool {
    let fixed = match bytes[0] {
        133 => 8,
        134 => 16,
        135 | 136 => 24,
        _ => 40,
    };
    let mut at = fixed;
    while at + 2 <= bytes.len() {
        let units = usize::from(bytes[at + 1]);
        if (bytes[at] == 3 && units < 4) || (bytes[at] == 4 && units < 6) {
            return true;
        }
        at += 8 * units.max(1);
    }
    false
}

fn word(bytes: &[u8], at: usize) -> u128 {
    u128::from_be_bytes(bytes[at..at + 16].try_into().expect("16 octets"))
}

/// The first rule of RFC 4861 a message breaks, read from its octets with
/// the case's envelope and interface. This is the test's own reading of
/// the RFC, independent of the code under test.
fn broken_rule(case: &Case, bytes: &[u8]) -> Option<&'static str> {
    let source = case.source;
    let destination = case.destination;
    let link_local = |a: u128| a >> 118 == 0x3fa;
    let multicast = |a: u128| a >> 120 == 0xff;
    let kind = bytes[0];
    let fixed = match kind {
        133 => 8,
        134 => 16,
        135 | 136 => 24,
        137 => 40,
        _ => return Some("not an ND type"),
    };
    if bytes[1] != 0 {
        return Some("ICMP Code is 0");
    }
    if bytes.len() < fixed {
        return Some("ICMP length");
    }
    // Option framing (4.6): every option has a nonzero length and fits.
    let mut at = fixed;
    let mut slla = false;
    while at < bytes.len() {
        if at + 2 > bytes.len() {
            return Some("option cut");
        }
        let units = usize::from(bytes[at + 1]);
        if units == 0 {
            return Some("option length zero");
        }
        if at + 8 * units > bytes.len() {
            return Some("option cut");
        }
        let used = match kind {
            133 | 135 => bytes[at] == 1,
            134 => matches!(bytes[at], 1 | 3 | 5),
            136 => bytes[at] == 2,
            _ => matches!(bytes[at], 2 | 4),
        };
        // A used option whose length breaks its format (RFC 2464 section
        // 6, RFC 4861 sections 4.6.2 and 4.6.4) may discard the message.
        let shaped = match bytes[at] {
            1 | 2 | 5 => units == 1,
            3 => units == 4 && bytes[at + 2] <= 128,
            _ => true,
        };
        if used && !shaped {
            return Some("used option malformed");
        }
        if bytes[at] == 1 {
            slla = true;
        }
        at += 8 * units;
    }
    match kind {
        133 => {
            if case.rx.role == Role::Host {
                return Some("hosts discard RS (6.1.1)");
            }
            if source == UNSPECIFIED && slla {
                return Some("unspecified source with SLLA (6.1.1)");
            }
        }
        134 => {
            if !link_local(source) {
                return Some("RA source link-local (6.1.2)");
            }
        }
        135 => {
            let target = word(bytes, 8);
            if multicast(target) {
                return Some("NS target multicast (7.1.1)");
            }
            if source == UNSPECIFIED
                && (destination >> 24 != 0xff_0200_0000_0000_0000_0000_01ff || slla)
            {
                return Some("NS from unspecified (7.1.1)");
            }
            let rx = &case.rx;
            if !(rx.assigned.contains(&target)
                || rx.proxied.contains(&target)
                || rx.tentative.contains(&target))
            {
                return Some("NS target not ours (7.2.3)");
            }
        }
        136 => {
            let target = word(bytes, 8);
            if multicast(target) {
                return Some("NA target multicast (7.1.2)");
            }
            if bytes[4] & 0x40 != 0 && multicast(destination) {
                return Some("solicited NA to multicast (7.1.2)");
            }
        }
        _ => {
            let target = word(bytes, 8);
            let redirected = word(bytes, 24);
            if !link_local(source) {
                return Some("Redirect source link-local (8.1)");
            }
            if multicast(redirected) {
                return Some("Redirect destination multicast (8.1)");
            }
            if !link_local(target) && target != redirected {
                return Some("Redirect target (8.1)");
            }
            if case.rx.first_hop(redirected) != Some(source) {
                return Some("Redirect not from the first hop (8.1)");
            }
        }
    }
    None
}

/// The destination check of RFC 4861 section 7.1.1 is on the IP
/// destination, which these cases keep, so the mutation corpus never
/// reaches it: it is checked here directly against the envelope.
#[test]
fn unspecified_source_solicitation_needs_a_solicited_node_destination() {
    let header = Header::NeighborSolicitation { target: ADDR_2 };
    let rx = Interface {
        tentative: vec![ADDR_2],
        ..Interface::host(&[])
    };
    let good =
        message(envelope(UNSPECIFIED, solicited_node(ADDR_2)), header, &[]).expect("a DAD probe");
    assert!(
        receive(
            envelope(UNSPECIFIED, solicited_node(ADDR_2)),
            rx.clone(),
            &good
        )
        .is_ok()
    );
    for destination in [ALL_NODES, ADDR_2] {
        let mut bytes = good.clone();
        fix_checksum(UNSPECIFIED, destination, &mut bytes);
        assert_eq!(
            receive(envelope(UNSPECIFIED, destination), rx.clone(), &bytes),
            Err(Error::Destination)
        );
    }
    assert!(ndp::PutMessage::new(envelope(UNSPECIFIED, ALL_NODES), header, &[]).is_err());
}
