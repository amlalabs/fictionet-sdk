//! Settings from the caller that the interface cannot take are refused,
//! with nothing changed, never a panic.

use fictionet_net::iface::{IFACE_MAX_ADDR_COUNT, IFACE_MAX_ROUTE_COUNT, Route};
use fictionet_net::time::Instant;
use fictionet_net::wire::{
    EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address, Ipv4Cidr, Ipv6Address,
    Ipv6Cidr, PrefixTooLong,
};
use fictionet_net::{Error, Limits, Net};

use super::memory::{links, net_at, net_limits};
use super::support::fixed_pipe::FixedPipe;

#[test]
fn an_all_zero_or_multicast_ethernet_address_is_refused_at_new() {
    for address in [[0; 6], [1, 0, 0, 0, 0, 2]] {
        let (mut d, _) = FixedPipe::pair();
        let got = Net::builder(super::net_config_of(
            HardwareAddress::Ethernet(EthernetAddress(address)),
            1,
            1,
        ))
        .limits(Limits::new())
        .build(&mut d, Instant::ZERO);
        assert_eq!(got.err(), Some(Error::Device));
    }
}

#[test]
fn a_hardware_address_of_another_medium_is_refused() {
    let (mut a, _) = links();
    let mut net = net_at(&mut a, 1, 1, net_limits(0, 0));
    assert_eq!(
        net.set_hardware_addr(HardwareAddress::Ethernet(EthernetAddress([
            2, 0, 0, 0, 0, 1
        ]))),
        Err(Error::HardwareAddress)
    );
    assert_eq!(net.hardware_addr(), HardwareAddress::Ip);
    assert_eq!(net.set_hardware_addr(HardwareAddress::Ip), Ok(()));
}

#[test]
fn an_all_zero_or_multicast_ethernet_address_is_refused_later() {
    let (mut d, _) = FixedPipe::pair();
    let own = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, 1]));
    let mut net = Net::builder(super::net_config_of(own, 1, 1))
        .limits(Limits::new())
        .build(&mut d, Instant::ZERO)
        .unwrap();
    for address in [[0; 6], [1, 0, 0, 0, 0, 2]] {
        assert_eq!(
            net.set_hardware_addr(HardwareAddress::Ethernet(EthernetAddress(address))),
            Err(Error::HardwareAddress)
        );
        assert_eq!(net.hardware_addr(), own);
    }
    assert_eq!(
        net.set_hardware_addr(HardwareAddress::Ip),
        Err(Error::HardwareAddress)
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
    let mut net = Net::builder(super::net_config_of(ethernet, 1, 1))
        .limits(Limits::new())
        .build(&mut a, Instant::ZERO)
        .unwrap();
    assert_eq!(net.hardware_addr(), HardwareAddress::Ip);
    assert_eq!(net.set_hardware_addr(other), Err(Error::HardwareAddress));
    assert_eq!(net.hardware_addr(), HardwareAddress::Ip);
    // An Ethernet device given no hardware address runs IP as well.
    let (mut d, _) = FixedPipe::pair();
    let mut net = Net::builder(super::net_config_of(HardwareAddress::Ip, 1, 1))
        .limits(Limits::new())
        .build(&mut d, Instant::ZERO)
        .unwrap();
    assert_eq!(net.hardware_addr(), HardwareAddress::Ip);
    assert_eq!(net.set_hardware_addr(other), Err(Error::HardwareAddress));
    assert_eq!(net.hardware_addr(), HardwareAddress::Ip);
}

#[test]
fn an_address_a_host_may_not_hold_is_refused_and_the_old_ones_kept() {
    let (mut a, _) = links();
    let mut net = net_at(&mut a, 1, 1, net_limits(0, 0));
    let before = net.ip_addrs().to_vec();
    let got = net.set_ip_addrs(&[IpCidr::new(IpAddress::v4(127, 0, 0, 1), 8).unwrap()]);
    assert_eq!(got, Err(Error::Address));
    assert_eq!(&net.ip_addrs()[..], &before[..]);
}

#[test]
fn more_addresses_or_routes_than_the_interface_holds_are_refused_and_the_old_ones_kept() {
    let (mut a, _) = links();
    let mut net = net_at(&mut a, 1, 1, net_limits(0, IFACE_MAX_ADDR_COUNT));
    let before = net.ip_addrs().to_vec();
    // IP and the link have places for half of the list in each family.
    let room = IFACE_MAX_ADDR_COUNT / 2;
    let four = |n: usize| IpCidr::new(IpAddress::v4(10, 0, n as u8, 1), 24).unwrap();
    let six =
        |n: usize| IpCidr::new(IpAddress::v6(0xfd00, 0, 0, n as u16, 0, 0, 0, 1), 64).unwrap();
    for many in [
        (0..=IFACE_MAX_ADDR_COUNT).map(four).collect::<Vec<_>>(),
        (0..=room).map(four).collect(),
        (0..=room).map(six).collect(),
        (0..=room).map(four).chain([six(0)]).collect(),
    ] {
        assert_eq!(net.set_ip_addrs(&many), Err(Error::Address), "{many:?}");
        assert_eq!(&net.ip_addrs()[..], &before[..]);
    }
    let full: Vec<IpCidr> = (0..room).map(four).chain((0..room).map(six)).collect();
    assert_eq!(net.set_ip_addrs(&full), Ok(()));
    assert_eq!(&net.ip_addrs()[..], &full[..]);
    // Each address of an accepted list is the host's.
    net.poll(Instant::ZERO, &mut a);
    for own in full {
        assert!(net.bind_udp((own.address(), 5000)).is_ok(), "{own}");
    }

    let route = Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, 9));
    assert_eq!(net.set_routes(&[route]), Ok(()));
    let many = vec![route; IFACE_MAX_ROUTE_COUNT + 1];
    assert_eq!(net.set_routes(&many), Err(Error::RouteTableFull));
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
    let mut net = net_at(&mut a, 1, 1, net_limits(0, 1));
    let good = Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, 9));
    assert_eq!(net.set_routes(&[good]), Ok(()));
    for group in [[224, 0, 0, 0], [224, 0, 0, 5], [239, 255, 255, 255]] {
        let default = Route::new_ipv4_gateway(Ipv4Address::from(group));
        let network = Route {
            cidr: IpCidr::new(IpAddress::v4(198, 51, 100, 0), 24).unwrap(),
            ..default
        };
        for list in [
            &[default][..],
            &[network],
            &[good, network],
            &[network, good],
        ] {
            assert_eq!(net.set_routes(list), Err(Error::RouteTableFull), "{list:?}");
            assert_eq!(&net.routes()[..], &[good]);
        }
    }
    let below = Route::new_ipv4_gateway(Ipv4Address::new(223, 255, 255, 255));
    assert_eq!(net.set_routes(&[below]), Ok(()));
    assert_eq!(&net.routes()[..], &[below]);
}

#[test]
fn a_prefix_longer_than_the_address_is_refused() {
    let v4 = Ipv4Address::new(10, 0, 0, 1);
    assert_eq!(Ipv4Cidr::new(v4, 33), Err(PrefixTooLong));
    assert!(Ipv4Cidr::new(v4, 32).is_ok());
    assert_eq!(
        Ipv6Cidr::new(Ipv6Address::LOCALHOST, 129),
        Err(PrefixTooLong)
    );
    assert!(Ipv6Cidr::new(Ipv6Address::LOCALHOST, 128).is_ok());
    assert_eq!(IpCidr::new(IpAddress::Ipv4(v4), 33), Err(PrefixTooLong));
    assert_eq!(
        IpCidr::new(IpAddress::Ipv6(Ipv6Address::LOCALHOST), 129),
        Err(PrefixTooLong)
    );
    assert!(IpCidr::new(IpAddress::Ipv6(Ipv6Address::LOCALHOST), 128).is_ok());
}

#[test]
fn an_invalid_gateway_keeps_the_existing_routes() {
    let (mut link, _) = links();
    let mut net = net_at(&mut link, 1, 1, net_limits(0, 0));
    let own = Ipv6Address::new(0xfd00, 1, 0, 0, 0, 0, 0, 1);
    net.set_ip_addrs(&[IpCidr::new(own.into(), 64).unwrap()])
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
                IpAddress::Ipv4(_) => IpCidr::new(IpAddress::v4(198, 51, 100, 0), 24).unwrap(),
                IpAddress::Ipv6(_) => {
                    IpCidr::new(IpAddress::v6(0x2001, 0xdb8, 0, 0, 0, 0, 0, 0), 64).unwrap()
                }
            },
            ..bad
        };
        for candidate in [bad, network] {
            assert_eq!(
                net.set_routes(&[candidate]),
                Err(Error::RouteTableFull),
                "{candidate:?}"
            );
            assert_eq!(&net.routes()[..], &[good]);
        }
    }
    assert_eq!(
        net.set_routes(&[Route::new_ipv6_gateway(own)]),
        Err(Error::RouteTableFull)
    );
    assert_eq!(&net.routes()[..], &[good]);
}

#[test]
fn an_address_that_would_make_an_ipv6_gateway_local_is_refused() {
    let (mut link, _) = links();
    let mut net = net_at(&mut link, 1, 1, net_limits(0, 0));
    let before = net.ip_addrs();
    let gateway = Ipv6Address::new(0xfd00, 1, 0, 0, 0, 0, 0, 1);
    let route = Route::new_ipv6_gateway(gateway);
    net.set_routes(&[route]).unwrap();

    let local = IpCidr::new(gateway.into(), 64).unwrap();
    assert_eq!(net.set_ip_addrs(&[local]), Err(Error::Address));
    assert_eq!(&net.ip_addrs()[..], &before[..]);
    assert_eq!(&net.routes()[..], &[route]);

    net.set_routes(&[]).unwrap();
    net.set_ip_addrs(&[local]).unwrap();
    assert_eq!(&net.ip_addrs()[..], &[local]);
}
