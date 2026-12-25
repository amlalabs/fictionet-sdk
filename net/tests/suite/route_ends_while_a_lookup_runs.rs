//! An ACK waits for the link address of a route's gateway, and the route ends. The gateway of the
//! route that is left is known, so the ACK can go from then on.

use fictionet_net::iface::Route;
use fictionet_net::time::{Duration, Instant};
use fictionet_net::wire::{
    EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint, Ipv4Address,
};
use fictionet_net::{Limits, Net, OwnedNet};

use super::no_neighbour_place_free::{frames, put};
use super::support::fixed_pipe::FixedPipe;

fn host(last: u8, address: IpAddress, prefix: u8, device: &mut FixedPipe) -> OwnedNet {
    let hardware = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last]));
    let mut net = Net::builder(super::net_config_of(hardware, u64::from(last), last))
        .limits(Limits::new().tcp(3, 4096, 4096).udp(1, 4, 2048))
        .build(device, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[IpCidr::new(address, prefix).unwrap()])
        .unwrap();
    net
}

fn route(to: IpAddress, prefix: u8, gateway: u8, ends: Option<Instant>) -> Route {
    Route {
        cidr: IpCidr::new(to, prefix).unwrap(),
        via_router: IpAddress::v4(10, 0, 0, gateway),
        preferred_until: None,
        expires_at: ends,
    }
}

/// The milliseconds after its segment came at which the host sent the ACK, when it polls each
/// millisecond or only when `poll_at` says so.
fn ack_after(every: bool) -> Option<u64> {
    let (mut port_a, mut port_b) = FixedPipe::pair();
    let far = IpAddress::v4(10, 9, 0, 5);
    let mut a = host(1, IpAddress::v4(10, 0, 0, 1), 24, &mut port_a);
    let mut b = host(2, far, 8, &mut port_b);
    let every_where = route(IpAddress::v4(0, 0, 0, 0), 0, 2, None);
    a.set_routes(&[every_where]).unwrap();
    let mut listener = b.listen(80).unwrap();
    let mut now = Instant::ZERO;
    for ms in 0..4000 {
        now = Instant::from_millis(ms);
        a.poll(now, &mut port_a);
        b.poll(now, &mut port_b);
    }
    a.learn_neighbour4(
        Ipv4Address::new(10, 0, 0, 2),
        EthernetAddress([2, 0, 0, 0, 0, 2]),
    );
    // The handle keeps the connection open.
    let _client = a.connect(IpEndpoint::new(far, 80), 0).unwrap();
    for ms in 4000..5000 {
        now = Instant::from_millis(ms);
        a.poll(now, &mut port_a);
        b.poll(now, &mut port_b);
    }
    let server = b.accept(&mut listener).unwrap().expect("the connection");
    let came = now + Duration::from_millis(1);
    // A better route by a gateway that answers no ARP ends after 400 ms.
    let short = route(
        IpAddress::v4(10, 9, 0, 0),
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
        if every || due.is_some_and(|at| at <= now) {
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
    let polled = ack_after(true);
    assert!(polled.is_some_and(|ms| ms <= 401), "{polled:?}");
    assert_eq!(ack_after(false), polled);
}
