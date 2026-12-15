//! Settings from the caller that the interface cannot take are refused,
//! with nothing changed, never a panic.

use fictionet_net::iface::{AddressRefused, HardwareAddrRefused, Route, Routes};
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
    let iface = net.iface_mut();
    assert_eq!(
        iface.set_hardware_addr(HardwareAddress::Ethernet(EthernetAddress([
            2, 0, 0, 0, 0, 1
        ]))),
        Err(HardwareAddrRefused)
    );
    assert_eq!(iface.hardware_addr(), HardwareAddress::Ip);
    assert_eq!(iface.set_hardware_addr(HardwareAddress::Ip), Ok(()));
}

#[test]
fn an_all_zero_or_multicast_ethernet_address_is_refused_later() {
    let (mut d, _) = FixedPipe::pair();
    let own = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, 1]));
    let mut net = Net::builder(super::net_config_of(own, 1, 1))
        .limits(Limits::new())
        .build(&mut d, Instant::ZERO)
        .unwrap();
    let iface = net.iface_mut();
    for address in [[0; 6], [1, 0, 0, 0, 0, 2]] {
        assert_eq!(
            iface.set_hardware_addr(HardwareAddress::Ethernet(EthernetAddress(address))),
            Err(HardwareAddrRefused)
        );
        assert_eq!(iface.hardware_addr(), own);
    }
    assert_eq!(
        iface.set_hardware_addr(HardwareAddress::Ip),
        Err(HardwareAddrRefused)
    );
    let other = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, 9]));
    assert_eq!(iface.set_hardware_addr(other), Ok(()));
    assert_eq!(iface.hardware_addr(), other);
}

#[test]
fn an_address_a_host_may_not_hold_is_refused_and_the_old_ones_kept() {
    let (mut a, _) = links();
    let mut net = net_at(&mut a, 1, 1, net_limits(0, 0));
    let iface = net.iface_mut();
    let before = iface.ip_addrs().to_vec();
    let got = iface.update_ip_addrs(|addrs| {
        addrs.clear();
        addrs
            .push(IpCidr::new(IpAddress::v4(127, 0, 0, 1), 8).unwrap())
            .unwrap();
    });
    assert_eq!(got, Err(AddressRefused));
    assert_eq!(iface.ip_addrs(), &before[..]);
    assert_eq!(iface.ipv4_addr(), Some(Ipv4Address::new(10, 0, 0, 1)));
}

#[test]
fn removing_a_route_past_the_end_removes_nothing() {
    let mut routes = Routes::new();
    let gateway = Ipv4Address::new(10, 0, 0, 9);
    routes.add_default_ipv4_route(gateway).unwrap();
    let mut got = Some(Route::new_ipv4_gateway(gateway));
    routes.update(|list| got = list.remove(1));
    assert_eq!(got, None);
    assert_eq!(
        routes.get_default_ipv4_route(),
        Some(Route::new_ipv4_gateway(gateway))
    );
    routes.update(|list| got = list.remove(0));
    assert_eq!(got, Some(Route::new_ipv4_gateway(gateway)));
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
