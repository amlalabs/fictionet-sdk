//! One interface answering as many addresses under AnyIP: a guest on the
//! link reaches 198.51.100.5 through its default route, the server holds
//! only 10.0.0.2 with a route 0.0.0.0/0 through that address, and answers
//! over TCP and UDP from the address it was sent to.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::Route;
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp;
use fictionet_net::time::Instant;
use fictionet_net::wire::{
    EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint, Ipv4Address,
};

use fictionet_net::{Net, OwnedNet, UdpMetadata};

use super::memory::net_sized;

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

const SITE: IpAddress = IpAddress::v4(198, 51, 100, 5);

fn net(device: &mut Pipe, last: u8) -> OwnedNet {
    let hardware = match device.medium {
        Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last])),
        _ => HardwareAddress::Ip,
    };
    // TCP buffers of 4096 octets; UDP queues of 4 datagrams of 2048
    // octets; one row of each.
    let mut net = Net::builder(super::net_config_of(hardware, u64::from(last), last))
        .limits(net_sized(1, 4096, 1, 4, 2048))
        .build(device, Instant::from_millis(0))
        .unwrap();
    net.iface_mut()
        .update_ip_addrs(|a| {
            a.push(IpCidr::new(IpAddress::v4(10, 0, 0, last), 24).unwrap())
                .unwrap()
        })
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

fn serve_as_site(medium: Medium) {
    let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
    let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
    let n = Rc::new(RefCell::new(0));
    let mut dg = Pipe {
        frame: Vec::new(),
        rx: x.clone(),
        tx: y.clone(),
        medium,
        sent: n.clone(),
    };
    let mut ds = Pipe {
        frame: Vec::new(),
        rx: y,
        tx: x,
        medium,
        sent: n,
    };
    let mut guest = net(&mut dg, 1);
    guest.iface_mut().update_routes(|r| {
        r.add_default_ipv4_route(Ipv4Address::new(10, 0, 0, 2))
            .unwrap();
    });
    let mut server = net(&mut ds, 2);
    server.iface_mut().set_any_ip(true);
    assert!(server.iface().any_ip());
    server.iface_mut().update_routes(|r| {
        r.update(|routes| {
            routes
                .push(Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, 2)))
                .unwrap()
        });
    });

    let mut listener = server.listen_with(80, |o| o.ack_delay = None).unwrap();
    let client = guest
        .connect_with(IpEndpoint::new(SITE, 80), 10000, |o| o.ack_delay = None)
        .unwrap();
    let resolver = server.bind_udp(53).unwrap();
    let asker = guest.bind_udp(5000).unwrap();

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
    assert_eq!(status.local, Some(IpEndpoint::new(SITE, 80).into()));
    assert_eq!(
        guest.tcp(&client).status().unwrap().remote,
        Some(IpEndpoint::new(SITE, 80).into())
    );
    server
        .tcp_mut(&accepted)
        .send(b"hello from the site")
        .unwrap();

    guest
        .udp_mut(&asker)
        .send_to(b"query", IpEndpoint::new(SITE, 53))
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
    assert_eq!(meta.endpoint(), IpEndpoint::new(SITE, 53));
}

#[test]
fn any_ip_serves_a_site_address_over_ip() {
    serve_as_site(Medium::Ip);
}

#[test]
fn any_ip_serves_a_site_address_over_ethernet() {
    serve_as_site(Medium::Ethernet);
}
