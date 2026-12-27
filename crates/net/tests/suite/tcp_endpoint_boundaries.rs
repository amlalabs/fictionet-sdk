//! TCP endpoint validation against configured interface address ranges.

use fictionet_core::Address;
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::socket::tcp;
use fictionet_net::socket::{Endpoint, ListenEndpoint};
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpCidr, Ipv4Address, Ipv6Address};
use fictionet_net::{Error, Net};

use super::memory::net_tcp_only;

fn active_open(
    addresses: &[(Ipv4Address, u8)],
    remote: Ipv4Address,
    source: Option<Ipv4Address>,
) -> Result<(), Error> {
    let mut device = Loopback::new(Medium::Ip);
    let mut net = Net::builder(
        HardwareAddress::Ip,
        super::secrets_of(1, 1),
        net_tcp_only(1, 64),
    )
    .build(&mut device, Instant::from_millis(0))
    .unwrap();
    let own: Vec<IpCidr> = addresses
        .iter()
        .map(|&(addr, prefix)| IpCidr::new(Address::from(addr), prefix).unwrap())
        .collect();
    net.set_ip_addrs(&own).unwrap();
    let remote = Endpoint::new(Address::from(remote), 80);
    let local = ListenEndpoint {
        address: source.map(Address::from),
        port: 10000,
    };
    match net.connect(remote, local) {
        Ok(socket) => {
            let status = net.tcp(&socket).status().unwrap();
            assert_eq!(status.state, tcp::State::SynSent);
            net.close(socket).unwrap();
            Ok(())
        }
        Err(e) => {
            // A refused open leaves the one row free again.
            let again = net.listen(80).unwrap();
            net.close(again).unwrap();
            Err(e)
        }
    }
}

#[test]
fn active_open_rejects_subnet_directed_broadcast() {
    let local = Ipv4Address::new(10, 0, 0, 1);
    for source in [None, Some(local)] {
        assert_eq!(
            active_open(&[(local, 24)], Ipv4Address::new(10, 0, 0, 255), source),
            Err(Error::Unaddressable)
        );
    }
}

#[test]
fn active_open_rejects_broadcast_for_each_broadcast_prefix_length() {
    let local = Ipv4Address::new(10, 0, 0, 1);
    // Not /0: its directed broadcast is 255.255.255.255, so a host may not
    // hold 10.0.0.1/0 and `set_ip_addrs` refuses it.
    for prefix in 1..31 {
        let remote = Ipv4Address::from_bits(local.to_bits() | (u32::MAX >> prefix));
        assert_eq!(
            active_open(&[(local, prefix)], remote, None),
            Err(Error::Unaddressable),
            "accepted broadcast for prefix {prefix}"
        );
    }
}

#[test]
fn active_open_checks_all_configured_subnets() {
    let local = Ipv4Address::new(10, 0, 0, 1);
    let other = Ipv4Address::new(192, 168, 1, 1);
    assert_eq!(
        active_open(
            &[(local, 24), (other, 24)],
            Ipv4Address::new(192, 168, 1, 255),
            Some(local)
        ),
        Err(Error::Unaddressable)
    );
}

#[test]
fn active_open_accepts_unicast_on_broadcast_subnet() {
    let local = Ipv4Address::new(10, 0, 0, 1);
    assert_eq!(
        active_open(&[(local, 24)], Ipv4Address::new(10, 0, 0, 2), None),
        Ok(())
    );
}

#[test]
fn active_open_accepts_point_to_point_peer_ending_in_all_ones() {
    let local = Ipv4Address::new(10, 0, 0, 254);
    assert_eq!(
        active_open(&[(local, 31)], Ipv4Address::new(10, 0, 0, 255), None),
        Ok(())
    );
}

#[test]
fn active_open_accepts_host_route_peer_ending_in_all_ones() {
    let local = Ipv4Address::new(10, 0, 0, 254);
    assert_eq!(
        active_open(&[(local, 32)], Ipv4Address::new(10, 0, 0, 255), None),
        Ok(())
    );
}

#[test]
fn active_open_rejects_limited_broadcast() {
    let local = Ipv4Address::new(10, 0, 0, 1);
    assert_eq!(
        active_open(&[(local, 32)], Ipv4Address::BROADCAST, None),
        Err(Error::Unaddressable)
    );
}

/// No datagram may go to these over the network (RFC 1122 3.2.1.3 (b) and (g)), so no SYN could.
#[test]
fn active_open_rejects_this_network_and_loopback() {
    let local = Ipv4Address::new(10, 0, 0, 1);
    for remote in [
        [0, 0, 0, 1],
        [0, 255, 255, 255],
        [127, 0, 0, 1],
        [127, 255, 255, 255],
    ] {
        let remote = Ipv4Address::from(remote);
        assert_eq!(
            active_open(&[(local, 24)], remote, None),
            Err(Error::Unaddressable),
            "accepted {remote}"
        );
    }
    for remote in [[1, 0, 0, 0], [126, 255, 255, 255], [128, 0, 0, 0]] {
        assert_eq!(
            active_open(&[(local, 24)], Ipv4Address::from(remote), None),
            Ok(())
        );
    }
}

/// The loopback address "must not be used as the destination address in IPv6 packets that are sent outside of a single
/// node" (RFC 4291 2.5.3).
#[test]
fn active_open_rejects_the_ipv6_loopback_address() {
    let mut device = Loopback::new(Medium::Ip);
    let mut net = Net::builder(
        HardwareAddress::Ip,
        super::secrets_of(1, 1),
        net_tcp_only(1, 64),
    )
    .build(&mut device, Instant::from_millis(0))
    .unwrap();
    let own = Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 1));
    net.set_ip_addrs(&[IpCidr::new(own, 64).unwrap()]).unwrap();
    let remote = Endpoint::new(Address::from(Ipv6Address::new(0, 0, 0, 0, 0, 0, 0, 1)), 80);
    assert_eq!(
        net.connect(remote, (own, 10000)).map(|_| ()),
        Err(Error::Unaddressable)
    );
}
