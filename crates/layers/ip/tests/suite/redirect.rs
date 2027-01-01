//! ICMPv4 Redirects (RFC 1122 section 3.2.2.2): which are followed, and
//! what they do to the messages the host owes.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_codec::checksum::internet;
use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Layer, Sending, Takes};
use fictionet_interface_datagrams::{DfMode, IpSend, Leading};
use fictionet_interface_packets::{IpInput, LinkCast, ToIp};
use fictionet_layer_ip::{
    Arenas, Cidr4, Config, FREE, Ip, Limits, Memory, Message, NO_CIDR4, NO_CIDR6, NO_MESSAGE,
    NO_ROUTE4, NO_ROUTE6, Route4, Route6, Slot, layout,
};

const ME: u32 = 0x0a00_0001;
const G1: u32 = 0x0a00_00fe;
const G2: u32 = 0x0a00_00fd;
const GATEWAY_A: u32 = 0x0a00_000a;
const GATEWAY_B: u32 = 0x0a00_000b;
const FAR_A: u32 = 0xc633_6405;
const FAR_B: u32 = 0xcb00_7109;

/// The layer's arenas in vectors, sized once when it is made.
struct Heap;

impl Memory for Heap {
    type Addresses4 = Vec<Cidr4>;
    type Addresses6 = Vec<fictionet_layer_ip::Cidr6>;
    type Routes4 = Vec<Route4>;
    type Routes6 = Vec<Route6>;
    type Slots = Vec<Slot>;
    type Reassembly = Vec<u8>;
    type Messages = Vec<Message>;
    type MessageBytes = Vec<u8>;
    type PathMtu4 = Vec<fictionet_layer_ip::PathMtu4>;
    type PathMtu6 = Vec<fictionet_layer_ip::Pmtu6>;
}

/// Arenas of vectors with what `layout` says `limits` need.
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

/// A host at `ME`/24 whose default gateway is `G1`.
fn layer() -> Ip<Heap> {
    let limits = Limits::new(1504);
    let mut config = Config::new(1500);
    config.gateway4 = G1;
    Ip::build(
        config,
        &limits,
        heap(&limits),
        &[Cidr4 {
            address: ME,
            prefix: 24,
        }],
        &[],
        &[],
        &[],
    )
    .expect("built")
}

/// An IPv4 datagram of `protocol` from `source` to `destination` carrying
/// `payload`, with Identification `id` and flags and fragment offset
/// `fragment`.
fn datagram(
    protocol: u8,
    (source, destination): (u32, u32),
    id: u16,
    fragment: u16,
    payload: &[u8],
) -> Vec<u8> {
    let mut p = vec![0u8; 20];
    p[0] = 0x45;
    p[2..4].copy_from_slice(&((20 + payload.len()) as u16).to_be_bytes());
    p[4..6].copy_from_slice(&id.to_be_bytes());
    p[6..8].copy_from_slice(&fragment.to_be_bytes());
    p[8] = 64;
    p[9] = protocol;
    p[12..16].copy_from_slice(&source.to_be_bytes());
    p[16..20].copy_from_slice(&destination.to_be_bytes());
    let sum = internet(&p);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    p.extend_from_slice(payload);
    p
}

/// An ICMP message of `kind` and `code` with the four octets after its
/// checksum `rest`, quoting a UDP datagram from `ME` to `remote`.
fn quoting(kind: u8, code: u8, rest: u32, remote: u32) -> Vec<u8> {
    let mut m = vec![kind, code, 0, 0];
    m.extend(rest.to_be_bytes());
    m.extend(datagram(17, (ME, remote), 0, 0x4000, &[0; 8]));
    let sum = internet(&m);
    m[2..4].copy_from_slice(&sum.to_be_bytes());
    m
}

/// A Redirect for the host (code 1) naming `gateway` for datagrams from
/// `ME` to `remote`.
fn redirect(remote: u32, gateway: u32) -> Vec<u8> {
    quoting(5, 1, gateway, remote)
}

/// An ICMP Echo Request.
fn echo() -> Vec<u8> {
    let mut m = vec![8, 0, 0, 0, 0, 1, 0, 1];
    let sum = internet(&m);
    m[2..4].copy_from_slice(&sum.to_be_bytes());
    m
}

/// `message` from `source` to `destination` as the link hands it up:
/// whole, or in two fragments that `id` names.
fn icmp_in(
    l: &mut Ip<Heap>,
    (source, destination): (u32, u32),
    link: LinkCast,
    fragments: Option<u16>,
    message: &[u8],
) -> Vec<Vec<u8>> {
    let ends = (source, destination);
    let packets = match fragments {
        None => vec![datagram(1, ends, 0, 0x4000, message)],
        Some(id) => vec![
            datagram(1, ends, id, 0x2000, &message[..16]),
            datagram(1, ends, id, 2, &message[16..]),
        ],
    };
    let mut handed_up = Vec::new();
    for p in &packets {
        if let Arrival::Up(_) | Arrival::Held =
            l.arrive(0, ToIp::Packet(IpInput::Ipv4 { bytes: p, link }))
        {
            handed_up.push(p.clone());
        }
    }
    handed_up
}

/// The next hops the messages owed leave by, in order.
fn hops(l: &mut Ip<Heap>) -> Vec<Address> {
    let mut hops = Vec::new();
    while let Some(h) = l.prepare(0) {
        l.emit(0, &mut vec![0; h.len]);
        hops.push(h.requested.next_hop);
    }
    hops
}

/// A UDP send of 20 octets from `ME` to `to`.
fn send(to: u32) -> IpSend<u32, Leading> {
    IpSend {
        source: Address::v4(ME),
        destination: Address::v4(to),
        protocol: 17,
        tos: 0,
        hop_limit: None,
        df_mode: DfMode::Want,
        options: Leading::NONE,
        payload: 20,
        receiver_limit: None,
        initializing: false,
    }
}

/// The first hop of a send from `ME` to `to`.
fn send_hop(l: &mut Ip<Heap>, to: u32) -> Address {
    let Sending::Now(h) = l.header(&send(to)) else {
        panic!("a send to {to:#x} has a route");
    };
    h.requested.next_hop
}

/// RFC 1122 section 3.2.2.2: "A host receiving a Redirect message MUST
/// update its routing information accordingly", also while it owes ICMP
/// messages, whether the Redirect came whole or in fragments: the messages
/// owed on the path go by the new gateway, the others as before, and none
/// is dropped.
#[test]
fn a_redirect_is_followed_while_messages_are_owed() {
    for fragments in [None, Some(77)] {
        let mut l = layer();
        icmp_in(&mut l, (FAR_A, ME), LinkCast::Unicast, None, &echo());
        icmp_in(&mut l, (FAR_B, ME), LinkCast::Unicast, None, &echo());
        icmp_in(
            &mut l,
            (G1, ME),
            LinkCast::Unicast,
            fragments,
            &redirect(FAR_A, G2),
        );
        assert_eq!(send_hop(&mut l, FAR_A), Address::v4(G2));
        assert_eq!(send_hop(&mut l, FAR_B), Address::v4(G1));
        assert_eq!(
            hops(&mut l),
            [Address::v4(G2), Address::v4(G1)],
            "{fragments:?}: the owed messages"
        );
    }
}

/// The host keeps one Redirect. One that replaces it for a destination by
/// another gateway sends a message owed on the path of the first back to the
/// static route of that path (RFC 1122 section 3.3.1.2).
#[test]
fn an_owed_message_goes_by_its_own_route_once_its_redirect_is_replaced() {
    let mut l = layer();
    for (prefix, gateway) in [(FAR_A, GATEWAY_A), (FAR_B, GATEWAY_B)] {
        assert!(l.host.add_route4(
            0,
            Route4 {
                prefix,
                prefix_len: 32,
                gateway,
                expires_at: u64::MAX,
            }
        ));
    }
    let mut arrive = |source, message: &[u8]| {
        icmp_in(&mut l, (source, ME), LinkCast::Unicast, None, message);
    };
    arrive(GATEWAY_A, &redirect(FAR_A, G1));
    arrive(FAR_A, &echo());
    arrive(GATEWAY_B, &redirect(FAR_B, G2));
    assert_eq!(send_hop(&mut l, FAR_A), Address::v4(GATEWAY_A));
    assert_eq!(send_hop(&mut l, FAR_B), Address::v4(G2));
    assert_eq!(hops(&mut l), [Address::v4(GATEWAY_A)]);
}

/// A route by one of the host's own addresses makes `FAR_A` the host's own under `any_ip`. The host's datagrams to it
/// go to no gateway, so a Redirect that names one for them changes nothing (RFC 1122 section 3.2.2.2).
#[test]
fn a_redirect_for_an_address_the_host_takes_in_is_not_followed() {
    let mut l = layer();
    icmp_in(
        &mut l,
        (G1, ME),
        LinkCast::Unicast,
        None,
        &redirect(FAR_A, G2),
    );
    l.set_any_ip(0, true);
    assert!(l.host.add_route4(
        0,
        Route4 {
            prefix: FAR_A,
            prefix_len: 32,
            gateway: ME,
            expires_at: u64::MAX,
        }
    ));
    let before = send_hop(&mut l, FAR_A);
    icmp_in(
        &mut l,
        (G2, FAR_A),
        LinkCast::Unicast,
        None,
        &redirect(FAR_A, GATEWAY_A),
    );
    assert_eq!(send_hop(&mut l, FAR_A), before);
}

/// On a loopback link a datagram may come from one of the host's own addresses. A Redirect from there, for an address
/// that a route by it makes the host's own under `any_ip`, changes nothing either.
#[test]
fn a_redirect_from_the_host_itself_for_an_address_it_takes_in_is_not_followed() {
    let limits = Limits::new(1504);
    let mut config = Config::new(1500);
    config.loopback = true;
    let addresses = [Cidr4 {
        address: ME,
        prefix: 24,
    }];
    let mut l = Ip::<Heap>::build(config, &limits, heap(&limits), &addresses, &[], &[], &[])
        .expect("built");
    l.set_any_ip(0, true);
    assert!(l.host.add_route4(
        0,
        Route4 {
            prefix: FAR_A,
            prefix_len: 32,
            gateway: ME,
            expires_at: u64::MAX,
        }
    ));
    let before = send_hop(&mut l, FAR_A);
    for to in [ME, FAR_A] {
        icmp_in(
            &mut l,
            (ME, to),
            LinkCast::Unicast,
            None,
            &redirect(FAR_A, GATEWAY_A),
        );
        assert_eq!(send_hop(&mut l, FAR_A), before, "sent to {to:#x}");
    }
}
