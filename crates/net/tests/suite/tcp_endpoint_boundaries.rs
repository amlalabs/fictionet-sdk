//! TCP endpoint validation against configured interface address ranges.

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{HardwareAddress, Ipv4Address, Ipv6Address};
use fictionet_net::error::{BindError, ConnectError, ListenError};
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::socket::LocalEndpoint;
use fictionet_net::socket::tcp;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, Route};

const TCP: TcpBuffers = super::memory::tcp_of(64);
const UDP: UdpBuffers = UdpBuffers::new();

fn active_open(
    addresses: &[(Ipv4Address, u8)],
    remote: Ipv4Address,
    source: Option<Ipv4Address>,
) -> Result<(), ConnectError> {
    active_open_by(addresses, &[], remote, source)
}

/// As [`active_open`], on a host with `routes`.
fn active_open_by(
    addresses: &[(Ipv4Address, u8)],
    routes: &[Route],
    remote: Ipv4Address,
    source: Option<Ipv4Address>,
) -> Result<(), ConnectError> {
    let mut device = Loopback::new(Medium::Ip);
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .build(&mut device, Instant::from_millis(1000))
        .unwrap();
    let own: Vec<Cidr> = addresses
        .iter()
        .map(|&(addr, prefix)| Cidr::new(Address::from(addr), prefix).unwrap())
        .collect();
    net.set_ip_addrs(&own).unwrap();
    net.set_routes(routes).unwrap();
    let remote = Endpoint::new(Address::from(remote), 80);
    let local = LocalEndpoint {
        address: source.map(Address::from),
        port: 10000.into(),
    };
    match net.connect(remote, local, TCP, TcpOptions::new()) {
        Ok(socket) => {
            let status = net.tcp(&socket).status().unwrap();
            assert_eq!(status.state, tcp::State::SynSent);
            net.close(socket).unwrap();
            Ok(())
        }
        Err(e) => {
            // A refused open leaves the one row free again.
            let again = net.listen(80, 1, TCP, TcpOptions::new()).unwrap();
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
            Err(ConnectError::Unaddressable)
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
            Err(ConnectError::Unaddressable),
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
        Err(ConnectError::Unaddressable)
    );
}

/// 169.254.255.255 is "the broadcast address for the Link-Local prefix" (RFC
/// 3927 section 2.6.2) at every host, on that prefix or not.
#[test]
fn active_open_rejects_the_link_local_broadcast() {
    let routes = [Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, 2))];
    for own in [
        (Ipv4Address::new(10, 0, 0, 1), 24),
        (Ipv4Address::new(169, 1, 0, 1), 8),
        (Ipv4Address::new(169, 254, 0, 1), 16),
    ] {
        for source in [None, Some(own.0)] {
            let open = |remote| active_open_by(&[own], &routes, remote, source);
            assert_eq!(
                open(Ipv4Address::new(169, 254, 255, 255)),
                Err(ConnectError::Unaddressable),
                "from {own:?}, source {source:?}"
            );
            assert_eq!(open(Ipv4Address::new(169, 254, 255, 254)), Ok(()));
        }
    }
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

/// A /32 address has no network of its own: a route leads to the peer.
#[test]
fn active_open_accepts_host_route_peer_ending_in_all_ones() {
    let local = Ipv4Address::new(10, 0, 0, 254);
    let router = Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, 1));
    assert_eq!(
        active_open_by(
            &[(local, 32)],
            &[router],
            Ipv4Address::new(10, 0, 0, 255),
            None
        ),
        Ok(())
    );
}

/// A remote off every network of the host is refused at the call unless a
/// route leads to it, as Linux's connect fails with `ENETUNREACH`. The routes
/// are those of the last `set_routes`, with no poll between.
#[test]
fn active_open_rejects_a_remote_no_route_leads_to() {
    let local = Ipv4Address::new(10, 0, 0, 1);
    let remote = Ipv4Address::new(192, 0, 2, 1);
    let default = Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, 2));
    let to = |a, prefix| Route {
        cidr: Cidr::new(Address::from(a), prefix).unwrap(),
        ..default
    };
    let expired = Route {
        expires_at: Some(Instant::from_millis(500)),
        ..default
    };
    // The host sends nothing to a router at a broadcast address.
    let broadcast = Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, 255));
    for source in [None, Some(local)] {
        for routes in [
            &[][..],
            &[to(Ipv4Address::new(198, 51, 100, 0), 24)],
            &[expired],
            &[broadcast],
        ] {
            assert_eq!(
                active_open_by(&[(local, 24)], routes, remote, source),
                Err(ConnectError::Unaddressable),
                "{routes:?}"
            );
        }
        for route in [default, to(Ipv4Address::new(192, 0, 2, 0), 24)] {
            assert_eq!(
                active_open_by(&[(local, 24)], &[route], remote, source),
                Ok(()),
                "{route:?}"
            );
        }
    }
}

/// An address is on its own network alone: from another one, a remote there
/// needs a route. With a link-local address at either end the remote is on the
/// link (RFC 3927 section 2.6.2).
#[test]
fn active_open_needs_no_route_on_the_link_of_its_address() {
    let one = Ipv4Address::new(10, 0, 0, 1);
    let two = Ipv4Address::new(192, 168, 1, 1);
    let own = [(one, 24), (two, 24)];
    let remote = Ipv4Address::new(192, 168, 1, 2);
    assert_eq!(active_open(&own, remote, None), Ok(()));
    assert_eq!(active_open(&own, remote, Some(two)), Ok(()));
    assert_eq!(
        active_open(&own, remote, Some(one)),
        Err(ConnectError::Unaddressable)
    );
    let link_local = Ipv4Address::new(169, 254, 1, 1);
    assert_eq!(active_open(&own, link_local, None), Ok(()));
    let far = Ipv4Address::new(8, 8, 8, 8);
    assert_eq!(active_open(&[(link_local, 16)], far, None), Ok(()));
}

#[test]
fn active_open_rejects_limited_broadcast() {
    let local = Ipv4Address::new(10, 0, 0, 1);
    assert_eq!(
        active_open(&[(local, 32)], Ipv4Address::BROADCAST, None),
        Err(ConnectError::Unaddressable)
    );
}

/// No datagram may go to these over the network (RFC 1122 3.2.1.3 (b) and (g)), so no SYN could.
#[test]
fn active_open_rejects_this_network_and_loopback() {
    let local = Ipv4Address::new(10, 0, 0, 1);
    let router = Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, 2));
    for remote in [
        [0, 0, 0, 1],
        [0, 255, 255, 255],
        [127, 0, 0, 1],
        [127, 255, 255, 255],
    ] {
        let remote = Ipv4Address::from(remote);
        assert_eq!(
            active_open_by(&[(local, 24)], &[router], remote, None),
            Err(ConnectError::Unaddressable),
            "accepted {remote}"
        );
    }
    for remote in [[1, 0, 0, 0], [126, 255, 255, 255], [128, 0, 0, 0]] {
        assert_eq!(
            active_open_by(&[(local, 24)], &[router], Ipv4Address::from(remote), None),
            Ok(())
        );
    }
}

/// The loopback address "must not be used as the destination address in IPv6 packets that are sent outside of a single
/// node" (RFC 4291 2.5.3).
#[test]
fn active_open_rejects_the_ipv6_loopback_address() {
    let mut device = Loopback::new(Medium::Ip);
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .build(&mut device, Instant::from_millis(0))
        .unwrap();
    let own = Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 1));
    net.set_ip_addrs(&[Cidr::new(own, 64).unwrap()]).unwrap();
    let remote = Endpoint::new(Address::from(Ipv6Address::new(0, 0, 0, 0, 0, 0, 0, 1)), 80);
    assert_eq!(
        net.connect(remote, (own, 10000), TCP, TcpOptions::new())
            .map(|_| ()),
        Err(ConnectError::Unaddressable)
    );
}

/// Port 0 names no port, in any call that takes one.
#[test]
fn a_local_port_of_zero_is_refused() {
    let mut device = Loopback::new(Medium::Ip);
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .tcp_capacity(1)
        .udp_capacity(1)
        .build(&mut device, Instant::from_millis(0))
        .unwrap();
    let own = Ipv4Address::new(10, 0, 0, 1);
    net.set_ip_addrs(&[Cidr::new(Address::from(own), 24).unwrap()])
        .unwrap();
    let remote = (Ipv4Address::new(10, 0, 0, 2), 80);
    assert_eq!(
        net.listen(0, 1, TCP, TcpOptions::new()).err(),
        Some(ListenError::Unaddressable)
    );
    assert_eq!(
        net.connect(remote, 0, TCP, TcpOptions::new()).err(),
        Some(ConnectError::Unaddressable)
    );
    assert_eq!(
        net.connect(remote, (own, 0), TCP, TcpOptions::new()).err(),
        Some(ConnectError::Unaddressable)
    );
    assert_eq!(
        net.bind_udp(0, UDP, UdpOptions::new()).err(),
        Some(BindError::Unaddressable)
    );
    assert_eq!(
        net.bind_udp((own, 0), UDP, UdpOptions::new()).err(),
        Some(BindError::Unaddressable)
    );
}
