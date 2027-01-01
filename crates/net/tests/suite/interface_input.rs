//! Settings from the caller that the interface cannot take are refused,
//! with nothing changed, never a panic.

use fictionet_core::{Address, Cidr, Time};
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv4Address, Ipv6Address};
use fictionet_net::error::{AddressRefused, BuildError, HardwareAddrRefused, RoutesRefused};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::{Error, IFACE_MAX_ADDR_COUNT, IFACE_MAX_ROUTE_COUNT, Net, Route};

use super::memory::{links, net_at};
use super::support::fixed_pipe::FixedPipe;

const UDP: UdpBuffers = super::memory::udp_of(8, 4096);

#[test]
fn an_all_zero_or_multicast_ethernet_address_is_refused_at_new() {
    for address in [[0; 6], [1, 0, 0, 0, 0, 2]] {
        let (mut d, _) = FixedPipe::pair();
        let got = Net::builder(
            HardwareAddress::Ethernet(EthernetAddress(address)),
            super::secrets_of(1, 1),
        )
        .build(&mut d, Time::ZERO);
        assert_eq!(got.err(), Some(BuildError::Device));
    }
}

#[test]
fn a_hardware_address_of_another_medium_is_refused() {
    let (mut a, _) = links();
    let mut net = net_at(&mut a, 1, 1);
    assert_eq!(
        net.set_hardware_addr(HardwareAddress::Ethernet(EthernetAddress([
            2, 0, 0, 0, 0, 1
        ]))),
        Err(HardwareAddrRefused)
    );
    assert_eq!(net.hardware_addr(), HardwareAddress::Ip);
    assert_eq!(net.set_hardware_addr(HardwareAddress::Ip), Ok(()));
}

#[test]
fn an_all_zero_or_multicast_ethernet_address_is_refused_later() {
    let (mut d, _) = FixedPipe::pair();
    let own = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, 1]));
    let mut net = Net::builder(own, super::secrets_of(1, 1))
        .build(&mut d, Time::ZERO)
        .unwrap();
    for address in [[0; 6], [1, 0, 0, 0, 0, 2]] {
        assert_eq!(
            net.set_hardware_addr(HardwareAddress::Ethernet(EthernetAddress(address))),
            Err(HardwareAddrRefused)
        );
        assert_eq!(net.hardware_addr(), own);
    }
    assert_eq!(
        net.set_hardware_addr(HardwareAddress::Ip),
        Err(HardwareAddrRefused)
    );
    let other = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, 9]));
    assert_eq!(net.set_hardware_addr(other), Ok(()));
    assert_eq!(net.hardware_addr(), other);
}

#[test]
fn the_hardware_address_is_the_links() {
    let ethernet = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, 1]));
    let other = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, 9]));
    // An IP device given an Ethernet address runs IP: no hardware address.
    let (mut a, _) = links();
    let mut net = Net::builder(ethernet, super::secrets_of(1, 1))
        .build(&mut a, Time::ZERO)
        .unwrap();
    assert_eq!(net.hardware_addr(), HardwareAddress::Ip);
    assert_eq!(net.set_hardware_addr(other), Err(HardwareAddrRefused));
    assert_eq!(net.hardware_addr(), HardwareAddress::Ip);
    // An Ethernet device given no hardware address is refused: on an
    // Ethernet, IP datagrams go in Ethernet frames (RFC 894).
    let (mut d, _) = FixedPipe::pair();
    let built =
        Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1)).build(&mut d, Time::ZERO);
    assert_eq!(built.err(), Some(BuildError::Device));
}

#[test]
fn an_address_a_host_may_not_hold_is_refused_and_the_old_ones_kept() {
    let (mut a, _) = links();
    let mut net = net_at(&mut a, 1, 1);
    let before = net.ip_addrs().to_vec();
    let got = net.set_ip_addrs(&[Cidr::new(Address::V4([127, 0, 0, 1]), 8).unwrap()]);
    assert_eq!(got, Err(AddressRefused));
    assert_eq!(net.ip_addrs(), before);
}

#[test]
fn more_addresses_or_routes_than_the_interface_holds_are_refused_and_the_old_ones_kept() {
    let (mut a, _) = links();
    let mut net = net_at(&mut a, 1, 1);
    let before = net.ip_addrs().to_vec();
    // IP and the link have places for half of the list in each family.
    let room = IFACE_MAX_ADDR_COUNT / 2;
    let four = |n: usize| Cidr::new(Address::V4([10, 0, n as u8, 1]), 24).unwrap();
    let six = |n: usize| {
        Cidr::new(
            Address::from(Ipv6Address::new(0xfd00, 0, 0, n as u16, 0, 0, 0, 1)),
            64,
        )
        .unwrap()
    };
    for many in [
        (0..=IFACE_MAX_ADDR_COUNT).map(four).collect::<Vec<_>>(),
        (0..=room).map(four).collect(),
        (0..=room).map(six).collect(),
        (0..=room).map(four).chain([six(0)]).collect(),
    ] {
        assert_eq!(net.set_ip_addrs(&many), Err(AddressRefused), "{many:?}");
        assert_eq!(net.ip_addrs(), before);
    }
    let full: Vec<Cidr> = (0..room).map(four).chain((0..room).map(six)).collect();
    assert_eq!(net.set_ip_addrs(&full), Ok(()));
    assert_eq!(net.ip_addrs(), full);
    // Each address of an accepted list is the host's.
    net.poll(Time::ZERO, &mut a);
    for own in full {
        assert!(
            net.bind_udp((own.address(), 5000), UDP, UdpOptions::new())
                .is_ok(),
            "{own}"
        );
    }

    let route = Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, 9));
    assert_eq!(net.set_routes(&[route]), Ok(()));
    let many = vec![route; IFACE_MAX_ROUTE_COUNT + 1];
    assert_eq!(net.set_routes(&many), Err(RoutesRefused::TooMany));
    assert_eq!(&net.routes()[..], &[route]);
    assert_eq!(net.set_routes(&many[1..]), Ok(()));
    assert_eq!(&net.routes()[..], &many[1..]);
    assert_eq!(net.set_routes(&[]), Ok(()));
    assert_eq!(&net.routes()[..], &[]);
}

/// Linux refuses it: `fib_check_nh_v4_gw`, "Nexthop has invalid gateway".
#[test]
fn a_route_by_a_router_that_is_an_ipv4_group_is_refused_and_the_old_ones_kept() {
    let (mut a, _) = links();
    let mut net = net_at(&mut a, 1, 1);
    let good = Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, 9));
    assert_eq!(net.set_routes(&[good]), Ok(()));
    for group in [[224, 0, 0, 0], [224, 0, 0, 5], [239, 255, 255, 255]] {
        let default = Route::new_ipv4_gateway(Ipv4Address::from(group));
        let network = Route {
            cidr: Cidr::new(Address::V4([198, 51, 100, 0]), 24).unwrap(),
            ..default
        };
        for list in [
            &[default][..],
            &[network],
            &[good, network],
            &[network, good],
        ] {
            assert_eq!(net.set_routes(list), Err(RoutesRefused::Router), "{list:?}");
            assert_eq!(&net.routes()[..], &[good]);
        }
    }
    let below = Route::new_ipv4_gateway(Ipv4Address::new(223, 255, 255, 255));
    assert_eq!(net.set_routes(&[below]), Ok(()));
    assert_eq!(&net.routes()[..], &[below]);
}

/// A program with one mistyped router need not look for too many routes.
#[test]
fn a_bad_router_is_told_apart_from_too_many_routes() {
    let (mut link, _) = links();
    let mut net = net_at(&mut link, 1, 1);
    let good = Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, 9));
    let bad = Route::new_ipv4_gateway(Ipv4Address::LOCALHOST);
    let many = net.set_routes(&[good; IFACE_MAX_ROUTE_COUNT + 1]);
    let router = net.set_routes(&[bad]);
    let text = |answer: Result<(), _>| Error::from(answer.unwrap_err()).to_string();
    assert_ne!(text(many), text(router));
}

#[test]
fn an_invalid_gateway_keeps_the_existing_routes() {
    let (mut link, _) = links();
    let mut net = net_at(&mut link, 1, 1);
    let own = Ipv6Address::new(0xfd00, 1, 0, 0, 0, 0, 0, 1);
    net.set_ip_addrs(&[Cidr::new(own.into(), 64).unwrap()])
        .unwrap();
    let good = Route::new_ipv6_gateway(Ipv6Address::new(0xfe80, 0, 0, 0, 0, 0, 0, 2));
    net.set_routes(&[good]).unwrap();

    for bad in [
        Route::new_ipv4_gateway(Ipv4Address::LOCALHOST),
        Route::new_ipv6_gateway(Ipv6Address::LOCALHOST),
        Route::new_ipv6_gateway(Ipv6Address::UNSPECIFIED),
        Route::new_ipv6_gateway(Ipv6Address::new(0xff02, 0, 0, 0, 0, 0, 0, 1)),
    ] {
        let network = Route {
            cidr: match bad.via_router {
                Address::V4(_) => Cidr::new(Address::V4([198, 51, 100, 0]), 24).unwrap(),
                Address::V6(_) => Cidr::new(
                    Address::from(Ipv6Address::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 0)),
                    64,
                )
                .unwrap(),
            },
            ..bad
        };
        for candidate in [bad, network] {
            assert_eq!(
                net.set_routes(&[candidate]),
                Err(RoutesRefused::Router),
                "{candidate:?}"
            );
            assert_eq!(&net.routes()[..], &[good]);
        }
    }
}
