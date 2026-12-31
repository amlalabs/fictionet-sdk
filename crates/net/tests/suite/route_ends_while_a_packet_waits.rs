//! A packet waits for the link address of a route's gateway, and the route ends. The gateway of the
//! route that is left is known, so the packet can go from then on, whatever the host does at that
//! time: the host asks for a poll, and sends it then.

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::Route;
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv4Address, Ipv6Address};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet, TcpStream, UdpSocket};

use super::no_neighbour_place_free::{frames, on_link, put};
use super::route_ends_while_a_lookup_runs::port_unreachable;
use super::support::fixed_pipe::FixedPipe;
use super::v6::eth_icmpv6;

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(2048).send_bytes(2048);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(2048);

const US: [u8; 6] = [2, 0, 0, 0, 0, 1];
const GATEWAY: [u8; 6] = [2, 0, 0, 0, 0, 2];
/// The first time at which the route is over.
const END: i64 = 6000;

/// The packet that waits.
#[derive(Clone, Copy, Debug)]
enum Waits {
    Datagram,
    Syn,
}

/// What the program does when the route ends. Else it polls when `poll_at` says so.
#[derive(Clone, Copy, Debug)]
enum AtTheEnd {
    Polls,
    /// It takes one frame in, an ICMP error for UDP.
    TakesOneFrame,
    /// It takes one frame in, and the device has none.
    TakesNoFrame,
    /// It polls, and the device takes no frame. A SYN is due again at that time.
    PollsAFullDevice,
}

/// A device that takes no frame and has none.
struct Full;

impl Device for Full {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        None
    }

    fn release(&mut self) {}

    fn transmit(&mut self, _: Instant, _: usize) -> Option<&mut [u8]> {
        None
    }

    fn send(&mut self) {}

    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ethernet,
            max_transmission_unit: 1514,
            ..DeviceCapabilities::default()
        }
    }
}

/// The host `host` of the far network `net`.
fn far(v6: bool, net: u8) -> Address {
    if v6 {
        Address::from(Ipv6Address::new(
            0x2001,
            0xdb8,
            u16::from(net),
            0,
            0,
            0,
            0,
            5,
        ))
    } else {
        Address::V4([10, net, 0, 5])
    }
}

fn route(v6: bool, net: Option<u8>, gateway: u8, ends: Option<Instant>) -> Route {
    let to = far(v6, net.unwrap_or(0));
    let prefix = match (net, v6) {
        (None, _) => 0,
        (Some(_), true) => 48,
        (Some(_), false) => 16,
    };
    Route {
        cidr: Cidr::new(to, prefix).unwrap(),
        via_router: on_link(v6, gateway),
        preferred_until: None,
        expires_at: ends,
    }
}

fn send(net: &mut OwnedNet, socket: &UdpSocket, to: Address, payload: &[u8]) {
    net.udp_mut(socket)
        .send_to(payload, Endpoint::new(to, 9000))
        .unwrap();
}

/// A Port Unreachable over IPv6 that quotes a datagram of the host. IP hands it to UDP.
fn port_unreachable6() -> Vec<u8> {
    let (us, them) = (0xfd00 << 112 | 1, 0x2001_0db8 << 96 | 5);
    let mut error = vec![1, 4, 0, 0, 0, 0, 0, 0, 0x60, 0, 0, 0, 0, 8, 17, 64];
    error.extend(u128::to_be_bytes(us));
    error.extend(u128::to_be_bytes(them));
    error.extend([0x10, 0, 0, 9, 0, 8, 0, 1]);
    eth_icmpv6(US, GATEWAY, 0xfd00 << 112 | 2, us, error)
}

/// The host at `END - 1000`, with a default route by a gateway it knows.
fn host(v6: bool, port: &mut FixedPipe, wire: &mut FixedPipe) -> (OwnedNet, UdpSocket) {
    let hardware = HardwareAddress::Ethernet(EthernetAddress(US));
    let mut net = Net::builder(hardware, super::secrets_of(1, 1))
        .tcp_capacity(2)
        .udp_capacity(1)
        .build(port, Instant::ZERO)
        .unwrap();
    let prefix = if v6 { 64 } else { 24 };
    net.set_ip_addrs(&[Cidr::new(on_link(v6, 1), prefix).unwrap()])
        .unwrap();
    net.set_routes(&[route(v6, None, 2, None)]).unwrap();
    for ms in (0..END - 1000).step_by(10) {
        net.poll(Instant::from_millis(ms), port);
    }
    let now = Instant::from_millis(END - 1000);
    let socket = net
        .bind_udp(LocalPort::Any, UDP, UdpOptions::new())
        .unwrap();
    if v6 {
        send(&mut net, &socket, far(v6, 8), b"first");
        net.poll(now, port);
        let mut answer = vec![136, 0, 0, 0, 0x60, 0, 0, 0];
        answer.extend(u128::to_be_bytes(0xfd00 << 112 | 2));
        answer.extend([2, 1]);
        answer.extend(GATEWAY);
        put(
            wire,
            &eth_icmpv6(US, GATEWAY, 0xfd00 << 112 | 2, 0xfd00 << 112 | 1, answer),
        );
        net.poll(now, port);
    } else {
        net.learn_neighbor(Ipv4Address::new(10, 0, 0, 2), EthernetAddress(GATEWAY));
    }
    frames(wire);
    (net, socket)
}

/// A connection asked of port 80 of `to`.
fn connect(net: &mut OwnedNet, to: Address) -> TcpStream {
    let to = Endpoint::new(to, 80);
    net.connect(to, LocalPort::Any, TCP, TcpOptions::new())
        .unwrap()
}

/// The time at which the packet goes.
fn goes_at(v6: bool, waits: Waits, program: AtTheEnd) -> Option<i64> {
    let (mut port, mut wire) = FixedPipe::pair();
    let (mut net, socket) = host(v6, &mut port, &mut wire);
    let syn = matches!(program, AtTheEnd::PollsAFullDevice).then(|| connect(&mut net, far(v6, 8)));
    net.poll(Instant::from_millis(END - 1000), &mut port);
    assert_eq!(frames(&mut wire).len(), usize::from(syn.is_some()));
    // A better route by a gateway that does not answer.
    let better = route(v6, Some(9), 3, Some(Instant::from_millis(END - 1)));
    net.set_routes(&[route(v6, None, 2, None), better]).unwrap();
    let to = far(v6, 9);
    // The handle keeps the connection open.
    let _stream = match waits {
        Waits::Datagram => {
            send(&mut net, &socket, to, b"it waits");
            None
        }
        Waits::Syn => Some(connect(&mut net, to)),
    };
    // It is the only packet to the far network 9.
    let (destination, to) = if v6 {
        (38..44, &[0x20, 1, 0xd, 0xb8, 0, 9][..])
    } else {
        (30..32, &[10, 9][..])
    };
    let mut due = Some(Instant::from_millis(END - 300));
    for ms in END - 300..END + 3000 {
        let now = Instant::from_millis(ms);
        if ms == END {
            match program {
                AtTheEnd::Polls => {}
                AtTheEnd::TakesOneFrame => {
                    let error = if v6 {
                        port_unreachable6()
                    } else {
                        port_unreachable()
                    };
                    put(&mut wire, &error);
                    net.poll_ingress_single(now, &mut port);
                }
                AtTheEnd::TakesNoFrame => {
                    net.poll_ingress_single(now, &mut Full);
                }
                AtTheEnd::PollsAFullDevice => {
                    net.poll(now, &mut Full);
                }
            }
            due = net.poll_at(now);
        }
        if due.is_some_and(|at| at <= now) {
            net.poll(now, &mut port);
            due = net.poll_at(now);
            if frames(&mut wire)
                .iter()
                .any(|f| f.get(destination.clone()) == Some(to))
            {
                return Some(ms);
            }
        }
    }
    None
}

#[test]
fn a_packet_goes_when_the_route_it_waits_for_ends() {
    for v6 in [false, true] {
        for waits in [Waits::Datagram, Waits::Syn] {
            for program in [
                AtTheEnd::Polls,
                AtTheEnd::TakesOneFrame,
                AtTheEnd::TakesNoFrame,
                AtTheEnd::PollsAFullDevice,
            ] {
                let at = goes_at(v6, waits, program);
                assert_eq!(at, Some(END), "IPv6 {v6}, {waits:?}, {program:?}");
            }
        }
    }
}
