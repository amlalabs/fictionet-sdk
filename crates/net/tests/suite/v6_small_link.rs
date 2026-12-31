//! A connect to an IPv6 peer, a join of an IPv6 group, and setting an IPv6
//! address on a link too small for IPv6 are refused: "IPv6 requires that every
//! link in the Internet have an MTU of 1280 octets or greater" (RFC 8200
//! section 5). On owned and on borrowed memory.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv6Address};
use fictionet_net::error::{AddressRefused, ConnectError};
use fictionet_net::memory::{IpMemory, LinkMemory};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{State, TcpBuffers, TcpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Limits, Net, Route, Secrets};
use fictionet_stack::sockets::{TcpMemory, UdpMemory};

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(512).send_bytes(512);

const LIMITS: Limits<'_> = Limits::new().tcp(&[(1, TCP)]);

/// A link of IP MTU `mtu` that takes every frame and brings none.
struct Port {
    medium: Medium,
    mtu: usize,
    frame: Vec<u8>,
}

impl Device for Port {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        None
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {}
    fn capabilities(&self) -> DeviceCapabilities {
        let header = match self.medium {
            Medium::Ethernet => 14,
            Medium::Ip => 0,
        };
        DeviceCapabilities {
            medium: self.medium,
            max_transmission_unit: self.mtu + header,
            ..DeviceCapabilities::default()
        }
    }
}

const SECRETS: Secrets = Secrets {
    tcp_sequence_numbers: [1; 32],
    tcp_ports: [2; 32],
    udp_ports: [5; 32],
    ipv4_identifications: [6; 32],
    neighbor_times: [3; 32],
    duplicate_address_nonces: [4; 32],
};

/// Connects on a link of IP MTU `mtu`, with the IPv6 address given to the
/// interface (`held`) or not, and with it named as the source or not.
fn connects<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    net: &mut Net<TM, UM, LM, IM>,
    medium: Medium,
    mtu: usize,
    held: bool,
) {
    let ours = Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 1));
    let peer = Endpoint::new(
        Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 2)),
        80,
    );
    let v4 = Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap();
    let small = mtu < 1280;
    net.set_ip_addrs(&[v4]).unwrap();
    // A way to the peer from an address that is not held too.
    net.set_routes(&[Route::new_ipv6_gateway(Ipv6Address::new(
        0xfe80, 0, 0, 0, 0, 0, 0, 2,
    ))])
    .unwrap();
    if held {
        // The host could never use the address on a small link: the list is
        // refused, all of it, and the addresses held stay. Linux makes no
        // IPv6 device under `IPV6_MIN_MTU` (`ipv6_add_dev`), so adding the
        // address fails with `EINVAL` ("IPv6 is disabled on this device").
        let six = Cidr::new(ours, 64).unwrap();
        for list in [&[six][..], &[v4, six]] {
            let answer = if small { Err(AddressRefused) } else { Ok(()) };
            assert_eq!(net.set_ip_addrs(list), answer, "IP MTU {mtu}, {list:?}");
            let holds = if small { &[v4][..] } else { list };
            assert_eq!(net.ip_addrs(), holds, "IP MTU {mtu}, {list:?}");
        }
    }
    // The set has one row: a refused connect gives it back.
    for _ in 0..2 {
        let named = net.connect(peer, (ours, LocalPort::Any), TCP, TcpOptions::new());
        assert_eq!(
            named.as_ref().err(),
            small.then_some(&ConnectError::Unaddressable)
        );
        if let Ok(s) = named {
            assert_eq!(net.tcp(&s).status().unwrap().state, State::SynSent);
            net.abort(s).unwrap();
        }
        // On Ethernet the address is under test, so the host has no source
        // to choose (RFC 4862 section 5.4).
        let unnamed = net.connect(peer, LocalPort::Any, TCP, TcpOptions::new());
        let none = small || !held || matches!(medium, Medium::Ethernet);
        assert_eq!(
            unnamed.as_ref().err(),
            none.then_some(&ConnectError::Unaddressable)
        );
        if let Ok(s) = unnamed {
            net.abort(s).unwrap();
        }
    }
    // IPv4 goes on such a link.
    let four = Endpoint::new(Address::V4([10, 0, 0, 2]), 80);
    assert!(
        net.connect(four, LocalPort::Any, TCP, TcpOptions::new())
            .is_ok()
    );
}

/// Joins an IPv6 and an IPv4 group on a link of IP MTU `mtu`. Linux makes no
/// IPv6 device under an MTU of 1280 (`ipv6_add_dev`) and answers the IPv6
/// join `EINVAL` (`__ipv6_dev_mc_inc`).
fn joins<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    net: &mut Net<TM, UM, LM, IM>,
    mtu: usize,
) {
    let six = Address::from(Ipv6Address::new(0xff05, 0, 0, 0, 0, 0, 0, 0x77));
    let carried = mtu >= 1280;
    assert_eq!(
        net.join_multicast_group(six).is_ok(),
        carried,
        "IP MTU {mtu}"
    );
    assert_eq!(net.has_multicast_group(six), carried, "IP MTU {mtu}");
    assert_eq!(
        net.leave_multicast_group(six).is_ok(),
        carried,
        "IP MTU {mtu}"
    );
    // IPv4 goes on such a link.
    assert!(
        net.join_multicast_group(Address::V4([239, 1, 1, 1]))
            .is_ok()
    );
}

fn on_each_memory(medium: Medium, mtu: usize) {
    let hardware = match medium {
        Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, 1])),
        Medium::Ip => HardwareAddress::Ip,
    };
    for held in [false, true] {
        let mut port = Port {
            medium,
            mtu,
            frame: Vec::new(),
        };
        let mut net = Net::builder(hardware, SECRETS)
            .build(&mut port, Instant::ZERO)
            .unwrap();
        connects(&mut net, medium, mtu, held);
        joins(&mut net, mtu);

        let mut memory = super::memory::octets_for(&LIMITS);
        let mut net = Net::builder_in(hardware, SECRETS, LIMITS)
            .build_in(&mut memory, &mut port, Instant::ZERO)
            .unwrap();
        connects(&mut net, medium, mtu, held);
        joins(&mut net, mtu);
    }
}

macro_rules! links {
    ($($name:ident: $medium:ident $mtu:literal;)*) => {$(
        #[test]
        fn $name() {
            on_each_memory(Medium::$medium, $mtu);
        }
    )*};
}

links! {
    bare_ip_68: Ip 68;
    bare_ip_576: Ip 576;
    bare_ip_1000: Ip 1000;
    bare_ip_1279: Ip 1279;
    bare_ip_1280: Ip 1280;
    ethernet_68: Ethernet 68;
    ethernet_576: Ethernet 576;
    ethernet_1000: Ethernet 1000;
    ethernet_1279: Ethernet 1279;
    ethernet_1280: Ethernet 1280;
}
