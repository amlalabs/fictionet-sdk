//! An ACK waits for the link address of a route's gateway, and the route ends. The gateway of the
//! route that is left is known, so the ACK can go from then on.

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::Route;
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv4Address};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::time::{Duration, Instant};
use fictionet_net::{Net, OwnedNet};

use super::no_neighbour_place_free::{frames, put};
use super::pair::{ipv4, unreachable};
use super::support::fixed_pipe::FixedPipe;

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(4096).send_bytes(4096);

fn host(last: u8, address: Address, prefix: u8, device: &mut FixedPipe) -> OwnedNet {
    let hardware = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last]));
    let mut net = Net::builder(hardware, super::secrets_of(u64::from(last), last))
        .tcp_capacity(3)
        .udp_capacity(1)
        .build(device, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(address, prefix).unwrap()])
        .unwrap();
    net
}

fn route(to: Address, prefix: u8, gateway: u8, ends: Option<Instant>) -> Route {
    Route {
        cidr: Cidr::new(to, prefix).unwrap(),
        via_router: Address::V4([10, 0, 0, gateway]),
        preferred_until: None,
        expires_at: ends,
    }
}

/// A Port Unreachable that quotes a datagram of the host. IP hands it to UDP.
pub fn port_unreachable() -> Vec<u8> {
    let datagram = [
        &ipv4(17, 7, 0, [10, 0, 0, 1], [10, 9, 0, 5], 28)[..],
        &[0x10, 0, 0, 9, 0, 8, 0, 0],
    ]
    .concat();
    let ethernet = [2, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 2, 8, 0];
    [&ethernet[..], &unreachable(3, 0, &datagram)].concat()
}

/// The host's program.
#[derive(Clone, Copy, PartialEq)]
enum Program {
    /// Polls each millisecond.
    Every,
    /// Polls when `poll_at` says so.
    Due,
    /// So does this one, but when the route ends it first takes one frame in, an ICMP error for UDP.
    DueAfterOneFrame,
}

/// The milliseconds after its segment came at which the host sent the ACK.
fn ack_after(program: Program) -> Option<u64> {
    let (mut port_a, mut port_b) = FixedPipe::pair();
    let far = Address::V4([10, 9, 0, 5]);
    let mut a = host(1, Address::V4([10, 0, 0, 1]), 24, &mut port_a);
    let mut b = host(2, far, 8, &mut port_b);
    let every_where = route(Address::V4([0, 0, 0, 0]), 0, 2, None);
    a.set_routes(&[every_where]).unwrap();
    let mut listener = b.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    let mut now = Instant::ZERO;
    for ms in 0..4000 {
        now = Instant::from_millis(ms);
        a.poll(now, &mut port_a);
        b.poll(now, &mut port_b);
    }
    a.learn_neighbor(
        Ipv4Address::new(10, 0, 0, 2),
        EthernetAddress([2, 0, 0, 0, 0, 2]),
    );
    // The handle keeps the connection open.
    let _client = a
        .connect(
            Endpoint::new(far, 80),
            LocalPort::Any,
            TCP,
            TcpOptions::new(),
        )
        .unwrap();
    for ms in 4000..5000 {
        now = Instant::from_millis(ms);
        a.poll(now, &mut port_a);
        b.poll(now, &mut port_b);
    }
    let server = b.accept(&mut listener).unwrap().expect("the connection");
    let came = now + Duration::from_millis(1);
    // A better route by a gateway that answers no ARP ends after 400 ms.
    let short = route(
        Address::V4([10, 9, 0, 0]),
        24,
        3,
        Some(came + Duration::from_millis(400)),
    );
    a.set_routes(&[every_where, short]).unwrap();
    b.tcp_mut(&server).send(b"four").unwrap();
    b.poll(came, &mut port_b);
    let sent = frames(&mut port_a);
    for frame in &sent {
        put(&mut port_b, frame);
    }
    let mut due = Some(came);
    for ms in 0..3000 {
        let now = came + Duration::from_millis(ms);
        if program == Program::DueAfterOneFrame && ms == 401 {
            put(&mut port_b, &port_unreachable());
            a.poll_ingress_single(now, &mut port_a);
            due = a.poll_at(now);
        }
        if program == Program::Every || due.is_some_and(|at| at <= now) {
            a.poll(now, &mut port_a);
            due = a.poll_at(now);
            let sent = frames(&mut port_b);
            if sent.iter().any(|f| f[12..14] == [8, 0] && f[23] == 6) {
                return Some(ms);
            }
        }
    }
    None
}

#[test]
fn an_ack_goes_when_the_route_it_waits_for_ends() {
    let polled = ack_after(Program::Every);
    assert!(polled.is_some_and(|ms| ms <= 401), "{polled:?}");
    assert_eq!(ack_after(Program::Due), polled);
}

/// The frame brings the clock of IP to the end of the route. The host still asks for a poll.
#[test]
fn an_ack_goes_when_a_frame_comes_as_the_route_it_waits_for_ends() {
    let sent = ack_after(Program::DueAfterOneFrame);
    assert!(sent.is_some_and(|ms| ms <= 401), "{sent:?}");
}
