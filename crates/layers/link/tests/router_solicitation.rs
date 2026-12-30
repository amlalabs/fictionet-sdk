//! Router Solicitations update an existing neighbor even without an address option.

use fictionet_core::layer::{Arrival, Takes};
use fictionet_interface_frames::Wire;
use fictionet_interface_packets::AddressRequest;
use fictionet_layer_link::nd::IsRouter;
use fictionet_layer_link::{
    Arenas, Config, Link, LinkOption, Medium, NdOut, RouterLink, Sources, When, ndwire,
};
use fictionet_proto_link::ndp::Header;

const OURS: [u8; 6] = [2, 0, 0, 0, 0, 1];
const PEER: [u8; 6] = [2, 0, 0, 0, 0, 2];
const SUBNET: u128 = 0x2001_0db8 << 96;
const SENDER: u128 = SUBNET + 2;

fn deliver(link: &mut Link<RouterLink>, source: u128, header: Header, option: LinkOption) {
    let message = NdOut {
        source,
        header,
        option,
        destination: SUBNET,
        to: OURS,
        anycast_at: When::Never,
    };
    assert!(ndwire::writable(&message, PEER));
    let mut frame = vec![0; 14 + ndwire::packet_len(&message)];
    frame[..6].copy_from_slice(&OURS);
    frame[6..12].copy_from_slice(&PEER);
    frame[12..14].copy_from_slice(&[0x86, 0xdd]);
    ndwire::write(&message, PEER, &mut frame[14..]);
    assert!(matches!(
        link.arrive(1, Wire { bytes: &frame }),
        Arrival::Done
    ));
}

#[test]
fn only_a_specified_sender_loses_its_router_flag() {
    let sources = Sources {
        nd: fictionet_core::NdSource::new([3; 32]),
        dad: fictionet_core::DadSource::new([4; 32]),
    };
    let mut link = Link::new(
        &Config::DEFAULT,
        Arenas::router(),
        Medium::Ethernet,
        OURS,
        sources,
        1500,
    )
    .expect("the default port fits");
    link.request(
        0,
        AddressRequest::Install {
            address: SUBNET,
            anycast: true,
            preferred_lifetime: None,
            valid_lifetime: None,
        },
    );
    deliver(
        &mut link,
        SENDER,
        Header::NeighborSolicitation { target: SUBNET },
        LinkOption::Source,
    );
    deliver(
        &mut link,
        SENDER,
        Header::NeighborAdvertisement {
            router: true,
            solicited: false,
            overrides: true,
            target: SENDER,
        },
        LinkOption::Target,
    );
    let entry = link
        .nd
        .entry(SENDER)
        .expect("learned from the solicitation");
    assert_eq!(entry.router, IsRouter::Yes);
    deliver(
        &mut link,
        0,
        Header::RouterSolicitation,
        LinkOption::Nothing,
    );
    assert_eq!(link.nd.entry(SENDER), Some(entry));
    assert_eq!(link.nd.entry(0), None);
    deliver(
        &mut link,
        SENDER,
        Header::RouterSolicitation,
        LinkOption::Nothing,
    );
    assert_eq!(
        link.nd.entry(SENDER),
        Some(fictionet_layer_link::nd::Entry {
            router: IsRouter::No,
            ..entry
        })
    );
}
