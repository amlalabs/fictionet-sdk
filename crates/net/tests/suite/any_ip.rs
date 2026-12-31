//! One interface answering as many addresses under AnyIP: a guest on the
//! link reaches 198.51.100.5 through its default route, the server holds
//! only 10.0.0.2 with a route 0.0.0.0/0 through that address, and answers
//! over TCP and UDP from the address it was sent to.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::Route;
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv4Address, Ipv6Address};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::time::Instant;

use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::{Net, OwnedNet, UdpMetadata};

const TCP: TcpBuffers = super::memory::tcp_of(4096);
const UDP: UdpBuffers = super::memory::udp_of(4, 2048);

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

struct Pipe {
    rx: Shared,
    tx: Shared,
    medium: Medium,
    sent: Rc<RefCell<usize>>,
    frame: Vec<u8>,
}

impl Device for Pipe {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.frame = self.rx.borrow_mut().pop_front()?;
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        let packet = core::mem::take(&mut self.frame);
        *self.sent.borrow_mut() += 1;
        assert!(*self.sent.borrow() < 100_000, "runaway sending");
        self.tx.borrow_mut().push_back(packet);
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: self.medium,
            max_transmission_unit: match self.medium {
                Medium::Ethernet => 1514,
                _ => 1500,
            },
            ..DeviceCapabilities::default()
        }
    }
}

const SITE: Address = Address::V4([198, 51, 100, 5]);

fn net(device: &mut Pipe, last: u8) -> OwnedNet {
    let hardware = match device.medium {
        Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last])),
        _ => HardwareAddress::Ip,
    };
    // TCP buffers of 4096 octets; UDP queues of 4 datagrams of 2048
    // octets; one row of each.
    let mut net = Net::builder(hardware, super::secrets_of(u64::from(last), last))
        .build(device, Instant::from_millis(0))
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, last]), 24).unwrap()])
        .unwrap();
    net
}

fn settle(now: Instant, pairs: &mut [(&mut OwnedNet, &mut Pipe); 2]) {
    let mut quiet = 0;
    for _ in 0..100 {
        for (n, d) in pairs.iter_mut() {
            n.poll(now, *d);
        }
        quiet = if pairs.iter().all(|(_, d)| d.rx.borrow().is_empty()) {
            quiet + 1
        } else {
            0
        };
        // A datagram from an address its socket is not bound to goes at
        // the poll after the one that looks the address up.
        if quiet == 2 {
            return;
        }
    }
    panic!("the link never went quiet");
}

fn pipes(medium: Medium) -> (Pipe, Pipe) {
    let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
    let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
    let n = Rc::new(RefCell::new(0));
    let dg = Pipe {
        frame: Vec::new(),
        rx: x.clone(),
        tx: y.clone(),
        medium,
        sent: n.clone(),
    };
    let ds = Pipe {
        frame: Vec::new(),
        rx: y,
        tx: x,
        medium,
        sent: n,
    };
    (dg, ds)
}

fn serve_as_site(medium: Medium) {
    let (mut dg, mut ds) = pipes(medium);
    let mut guest = net(&mut dg, 1);
    guest
        .set_routes(&[Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, 2))])
        .unwrap();
    let mut server = net(&mut ds, 2);
    server.set_any_ip(true);
    assert!(server.any_ip());
    server
        .set_routes(&[Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, 2))])
        .unwrap();

    let mut listener = server
        .listen(80, 1, TCP, TcpOptions::new().ack_delay(None))
        .unwrap();
    let client = guest
        .connect(
            Endpoint::new(SITE, 80),
            10000,
            TCP,
            TcpOptions::new().ack_delay(None),
        )
        .unwrap();
    let resolver = server.bind_udp(53, UDP, UdpOptions::new()).unwrap();
    let asker = guest.bind_udp(5000, UDP, UdpOptions::new()).unwrap();

    let mut now = 0;
    for _ in 0..4 {
        settle(
            Instant::from_millis(now),
            &mut [(&mut guest, &mut dg), (&mut server, &mut ds)],
        );
    }
    let accepted = server.accept(&mut listener).unwrap().expect("a connection");
    let status = server.tcp(&accepted).status().unwrap();
    assert_eq!(status.state, tcp::State::Established);
    assert_eq!(status.local, Some(Endpoint::new(SITE, 80)));
    assert_eq!(
        guest.tcp(&client).status().unwrap().remote,
        Some(Endpoint::new(SITE, 80))
    );
    server
        .tcp_mut(&accepted)
        .send(b"hello from the site")
        .unwrap();

    guest
        .udp_mut(&asker)
        .send_to(b"query", Endpoint::new(SITE, 53))
        .unwrap();
    now += 1;
    settle(
        Instant::from_millis(now),
        &mut [(&mut guest, &mut dg), (&mut server, &mut ds)],
    );
    let mut sink = [0; 64];
    let n = guest.tcp_mut(&client).recv(&mut sink).unwrap();
    assert_eq!(&sink[..n], b"hello from the site");

    let (n, meta) = server.udp_mut(&resolver).recv_from(&mut sink).unwrap();
    assert_eq!(&sink[..n], b"query");
    assert_eq!(meta.local_address(), Some(SITE));
    let reply = UdpMetadata::new(meta.endpoint(), Some(SITE));
    server.udp_mut(&resolver).send_to(b"answer", reply).unwrap();
    now += 1;
    settle(
        Instant::from_millis(now),
        &mut [(&mut guest, &mut dg), (&mut server, &mut ds)],
    );
    let (n, meta) = guest.udp_mut(&asker).recv_from(&mut sink).unwrap();
    assert_eq!(&sink[..n], b"answer");
    assert_eq!(meta.endpoint(), Endpoint::new(SITE, 53));
}

#[test]
fn any_ip_serves_a_site_address_over_ip() {
    serve_as_site(Medium::Ip);
}

#[test]
fn any_ip_serves_a_site_address_over_ethernet() {
    serve_as_site(Medium::Ethernet);
}

fn serve_as_ipv6_site(medium: Medium) {
    let (mut dg, mut ds) = pipes(medium);
    let mut guest = net(&mut dg, 1);
    let mut server = net(&mut ds, 2);
    let guest_addr = Ipv6Address::new(0xfd00, 1, 0, 0, 0, 0, 0, 1);
    let server_addr = Ipv6Address::new(0xfd00, 1, 0, 0, 0, 0, 0, 2);
    let site = Endpoint::new(
        Address::from(Ipv6Address::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 5)),
        80,
    );
    guest
        .set_ip_addrs(&[Cidr::new(guest_addr.into(), 64).unwrap()])
        .unwrap();
    server
        .set_ip_addrs(&[Cidr::new(server_addr.into(), 64).unwrap()])
        .unwrap();
    let route = Route::new_ipv6_gateway(server_addr);
    guest.set_routes(&[route]).unwrap();
    server.set_any_ip(true);
    server.set_routes(&[route]).unwrap();

    let mut peers = [(&mut guest, &mut dg), (&mut server, &mut ds)];
    settle(Instant::ZERO, &mut peers);
    // Ethernet addresses become usable after duplicate address detection.
    let now = Instant::from_millis(if medium == Medium::Ethernet { 1000 } else { 0 });
    settle(now, &mut peers);

    let mut listener = server.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    let client = guest.connect(site, 10000, TCP, TcpOptions::new()).unwrap();
    settle(now, &mut [(&mut guest, &mut dg), (&mut server, &mut ds)]);
    let accepted = server.accept(&mut listener).unwrap().expect("a connection");
    let status = server.tcp(&accepted).status().unwrap();
    assert_eq!(status.state, tcp::State::Established);
    assert_eq!(status.local, Some(site));
    assert_eq!(
        guest.tcp(&client).status().unwrap().state,
        tcp::State::Established
    );
}

#[test]
fn any_ip_serves_an_ipv6_site_through_a_local_default_route() {
    serve_as_ipv6_site(Medium::Ip);
    serve_as_ipv6_site(Medium::Ethernet);
}

/// IP refuses the data of a stream from an address the server only takes in while `any_ip` is off. Right after `any_ip`
/// is on again, `poll_at` says now, and the poll sends the data.
#[test]
fn any_ip_on_again_lets_a_refused_segment_go_now() {
    let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
    let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
    let n = Rc::new(RefCell::new(0));
    let mut dg = Pipe {
        frame: Vec::new(),
        rx: x.clone(),
        tx: y.clone(),
        medium: Medium::Ip,
        sent: n.clone(),
    };
    let mut ds = Pipe {
        frame: Vec::new(),
        rx: y,
        tx: x.clone(),
        medium: Medium::Ip,
        sent: n,
    };
    let mut guest = net(&mut dg, 1);
    let by = |last| [Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, last))];
    guest.set_routes(&by(2)).unwrap();
    let mut server = net(&mut ds, 2);
    server.set_any_ip(true);
    server.set_routes(&by(2)).unwrap();
    let mut listener = server.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    let _client = guest
        .connect(Endpoint::new(SITE, 80), 10000, TCP, TcpOptions::new())
        .unwrap();
    for ms in 0..4 {
        settle(
            Instant::from_millis(ms),
            &mut [(&mut guest, &mut dg), (&mut server, &mut ds)],
        );
    }
    let stream = server.accept(&mut listener).unwrap().unwrap();
    let now = Instant::from_millis(50);
    server.poll(now, &mut ds);
    server.set_any_ip(false);
    server.tcp_mut(&stream).send(b"data").unwrap();
    server.poll(now, &mut ds);
    let refused = x.borrow().len();
    assert!(server.poll_at(now).is_some_and(|due| due > now));
    server.set_any_ip(true);
    let due = server.poll_at(now);
    server.poll(now, &mut ds);
    assert_eq!(x.borrow().len(), refused + 1, "the data goes at {now:?}");
    assert_eq!(due, Some(now));
}

/// A datagram from such an address waits for ARP. Right after `any_ip` is off, `poll_at` says now, and the poll tells
/// that the datagram cannot go.
#[test]
fn any_ip_off_refuses_a_waiting_datagram_now() {
    let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
    let mut ds = Pipe {
        frame: Vec::new(),
        rx: Rc::new(RefCell::new(VecDeque::new())),
        tx: x,
        medium: Medium::Ethernet,
        sent: Rc::new(RefCell::new(0)),
    };
    let mut server = net(&mut ds, 2);
    server.set_any_ip(true);
    server
        .set_routes(&[Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, 2))])
        .unwrap();
    let now = Instant::from_millis(50);
    server.poll(now, &mut ds);
    let socket = server.bind_udp(53, UDP, UdpOptions::new()).unwrap();
    let to = UdpMetadata::new(Endpoint::new(Address::V4([10, 0, 0, 9]), 9), Some(SITE));
    server.udp_mut(&socket).send_to(b"data", to).unwrap();
    server.poll(now, &mut ds);
    assert!(server.poll_at(now).is_some_and(|due| due > now));
    server.set_any_ip(false);
    let due = server.poll_at(now);
    server.poll(now, &mut ds);
    assert!(server.udp_mut(&socket).take_error().unwrap().is_some());
    assert_eq!(due, Some(now));
}
