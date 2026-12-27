//! The connected UDP binding: a logical datagram forwarded in a UDP
//! datagram between two fixed endpoints, and taken back out on the peer.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Layer, Learns, Sending, Takes};
use fictionet_interface_datagrams::{
    Datagram, DatagramDelivery, DatagramEndpoints, DatagramSource, DfMode, Errored, IcmpMessage,
    IpSend, LinkCast, SendRefusal, Specific, TooBig, Up, Upward,
};
use fictionet_layer_udp::{ConnectedUdp, Peer};

const INNER: u8 = 6;
const LEFT: Address = Address::V4([10, 0, 0, 1]);
const RIGHT: Address = Address::V4([10, 0, 0, 2]);
const OUTER_LEFT: Peer = Peer {
    address: Address::V4([10, 0, 0, 3]),
    port: 10003,
};
const OUTER_RIGHT: Peer = Peer {
    address: Address::V4([10, 0, 0, 4]),
    port: 10004,
};

fn pair(limit: u32) -> (ConnectedUdp, ConnectedUdp) {
    (
        ConnectedUdp::new(OUTER_LEFT, OUTER_RIGHT, LEFT, RIGHT, INNER, limit).unwrap(),
        ConnectedUdp::new(OUTER_RIGHT, OUTER_LEFT, RIGHT, LEFT, INNER, limit).unwrap(),
    )
}

fn request(payload: u32) -> IpSend<u32, ()> {
    IpSend {
        source: LEFT,
        destination: RIGHT,
        protocol: INNER,
        tos: 0,
        hop_limit: None,
        df_mode: DfMode::Do,
        options: (),
        payload,
        receiver_limit: None,
        initializing: false,
    }
}

fn outer(packet: &[u8]) -> Datagram<&[u8]> {
    Datagram {
        packet,
        endpoints: DatagramEndpoints::V4 {
            source: u32::from_be_bytes([10, 0, 0, 3]),
            destination: u32::from_be_bytes([10, 0, 0, 4]),
        },
        traffic_class: 0,
        delivery: DatagramDelivery::Unicast,
        source_class: DatagramSource::Unicast,
        start: 0,
        end: packet.len() as u32,
        specific: Specific::Destination,
        link: LinkCast::Unicast,
        reply_allowed: true,
        directed_broadcast: false,
        source_directed_broadcast: false,
        from_outside: true,
        source_anycast: false,
    }
}

#[test]
fn a_forwarded_datagram_arrives_with_its_logical_endpoints() {
    let (mut left, mut right) = pair(1_000);
    let inner = *b"inner transport octets";
    let sent = request(inner.len() as u32);
    let Sending::Now(header) = Layer::header(&mut left, &sent) else {
        panic!("the binding must admit the datagram");
    };
    assert_eq!(header.len, 8);
    assert_eq!(header.requested.source, OUTER_LEFT.address);
    assert_eq!(header.requested.destination, OUTER_RIGHT.address);
    assert_eq!(header.requested.protocol, 17);
    assert_eq!(header.requested.payload, inner.len() as u32 + 8);

    let mut frame = vec![0u8; header.len + inner.len()];
    frame[header.len..].copy_from_slice(&inner);
    Layer::wrap(&mut left, 1, &sent, &mut frame);

    let arrival = Takes::arrive(
        &mut right,
        1,
        Up::Upward(Upward::Transport {
            protocol: 17,
            d: outer(&frame),
        }),
    );
    let Arrival::Up(Up::Upward(Upward::Transport { protocol, d })) = arrival else {
        panic!("the binding must hand up the inner datagram");
    };
    assert_eq!(protocol, INNER);
    assert_eq!(d.datagram(), &inner);
    assert_eq!(d.endpoints.addresses(), (LEFT, RIGHT));
    assert!(matches!(d.delivery, DatagramDelivery::Unicast));
}

#[test]
fn a_datagram_from_another_port_is_dropped() {
    let (_, mut right) = pair(1_000);
    let other_port = Peer {
        address: OUTER_LEFT.address,
        port: OUTER_LEFT.port + 2,
    };
    let mut other = ConnectedUdp::new(other_port, OUTER_RIGHT, LEFT, RIGHT, INNER, 1_000).unwrap();
    let inner = [7u8; 12];
    let sent = request(inner.len() as u32);
    let mut frame = vec![0u8; 8 + inner.len()];
    frame[8..].copy_from_slice(&inner);
    Layer::wrap(&mut other, 1, &sent, &mut frame);
    let arrival = Takes::arrive(
        &mut right,
        1,
        Up::Upward(Upward::Transport {
            protocol: 17,
            d: outer(&frame),
        }),
    );
    assert!(matches!(arrival, Arrival::Done));
}

#[test]
fn refusals_carry_the_inner_capacity() {
    let (mut left, _) = pair(100);
    assert!(matches!(
        Layer::header(&mut left, &request(93)),
        Sending::Never(SendRefusal::TooLarge(92))
    ));
    assert_eq!(
        Layer::forward_refusal(&left, SendRefusal::TooLarge(100)),
        SendRefusal::TooLarge(92)
    );
    let mut wrong = request(10);
    wrong.protocol = 17;
    assert!(matches!(
        Layer::header(&mut left, &wrong),
        Sending::Never(SendRefusal::Arguments)
    ));
}

/// Hands `left` a router's Fragmentation Needed about a datagram from `from`
/// to `to`, with next-hop MTU 60, and takes what `left` learned of the path.
fn fragmentation_needed(left: &mut ConnectedUdp, from: Peer, to: Peer) -> Option<TooBig> {
    let mut quoted = vec![0u8; 36];
    quoted[28..30].copy_from_slice(&from.port.to_be_bytes());
    quoted[30..32].copy_from_slice(&to.port.to_be_bytes());
    let ends = |source: Address, destination: Address| match (source, destination) {
        (Address::V4(source), Address::V4(destination)) => DatagramEndpoints::V4 {
            source: u32::from_be_bytes(source),
            destination: u32::from_be_bytes(destination),
        },
        _ => panic!("IPv4 only"),
    };
    let arrival = Takes::arrive(
        left,
        1,
        Up::Upward(Upward::Error {
            protocol: 17,
            e: Errored {
                packet: &quoted,
                control_endpoints: ends(Address::V4([10, 0, 0, 9]), OUTER_LEFT.address),
                quoted_endpoints: ends(from.address, to.address),
                quoted_ip_len: 100,
                quoted_header_len: 20,
                icmp: IcmpMessage {
                    kind: 3,
                    code: 4,
                    rest: [0, 0, 0, 60],
                },
                start: 0,
                upper: 28,
                end: 36,
                protocol: 17,
                hop_limit: 64,
                fragment_header: false,
                specific: Specific::Destination,
            },
        }),
    );
    assert!(matches!(arrival, Arrival::Done));
    left.learned()
}

#[test]
fn a_path_error_lowers_the_limit_of_its_own_flow_alone() {
    let (mut left, _) = pair(1_000);
    let port = |peer: Peer| Peer { port: 9, ..peer };
    let address = |peer: Peer| Peer {
        address: LEFT,
        ..peer
    };
    for (from, to) in [
        (port(OUTER_LEFT), OUTER_RIGHT),
        (OUTER_LEFT, port(OUTER_RIGHT)),
        (address(OUTER_LEFT), OUTER_RIGHT),
        (OUTER_LEFT, address(OUTER_RIGHT)),
    ] {
        assert!(fragmentation_needed(&mut left, from, to).is_none());
        assert!(matches!(left.header(&request(992)), Sending::Now(_)));
    }
    let lesson = fragmentation_needed(&mut left, OUTER_LEFT, OUTER_RIGHT).unwrap();
    assert_eq!((lesson.destination, lesson.mtu), (OUTER_RIGHT.address, 60));
    assert!(left.learned().is_none(), "the lesson is taken once");
    assert!(matches!(
        left.header(&request(33)),
        Sending::Never(SendRefusal::TooLarge(32))
    ));
}
