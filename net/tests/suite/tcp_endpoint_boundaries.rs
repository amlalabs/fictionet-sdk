//! TCP endpoint validation against configured interface address ranges.

use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::socket::tcp;
use fictionet_net::time::Instant;
use fictionet_net::wire::{
    HardwareAddress, IpAddress, IpCidr, IpEndpoint, IpListenEndpoint, Ipv4Address,
};
use fictionet_net::{Error, Net};

use super::memory::net_tcp_only;

fn active_open(
    addresses: &[(Ipv4Address, u8)],
    remote: Ipv4Address,
    source: Option<Ipv4Address>,
) -> Result<(), Error> {
    let mut device = Loopback::new(Medium::Ip);
    let mut net = Net::builder(super::net_config_of(HardwareAddress::Ip, 1, 1))
        .limits(net_tcp_only(1, 64))
        .build(&mut device, Instant::from_millis(0))
        .unwrap();
    net.iface_mut()
        .update_ip_addrs(|addrs| {
            for &(addr, prefix) in addresses {
                addrs
                    .push(IpCidr::new(IpAddress::Ipv4(addr), prefix).unwrap())
                    .unwrap();
            }
        })
        .unwrap();
    let remote = IpEndpoint::new(IpAddress::Ipv4(remote), 80);
    let local = IpListenEndpoint {
        addr: source.map(IpAddress::Ipv4),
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
            // A refused open leaves nothing on the row: it is free again,
            // with no local or remote end.
            let (_, sockets) = net.split();
            assert_eq!(sockets.tcp_at(0), None);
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
    // hold 10.0.0.1/0 and `update_ip_addrs` refuses it.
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
