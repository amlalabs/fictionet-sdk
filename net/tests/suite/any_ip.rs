//! One interface answering as many addresses under AnyIP: a guest on the
//! link reaches 198.51.100.5 through its default route, the server holds
//! only 10.0.0.2 with a route 0.0.0.0/0 through that address, and answers
//! over TCP and UDP from the address it was sent to.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_core::Address;
use fictionet_net::iface::{Interface, OwnedSocketSet, Route};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp;
use fictionet_net::time::Instant;
use fictionet_net::wire::{
    EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint, Ipv4Address,
};

use super::memory::{owned, sized, tcp_options};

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
const SITE_ADDRESS: Address = Address::V4([198, 51, 100, 5]);

fn iface(device: &mut Pipe, last: u8) -> Interface {
    let hardware = match device.medium {
        Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last])),
        _ => HardwareAddress::Ip,
    };
    let mut iface = Interface::new(
        super::config_of(hardware, u64::from(last)),
        device,
        Instant::from_millis(0),
    )
    .unwrap();
    iface
        .update_ip_addrs(|a| {
            a.push(IpCidr::new(IpAddress::v4(10, 0, 0, last), 24).unwrap())
                .unwrap()
        })
        .unwrap();
    iface
}

fn settle(now: Instant, pairs: &mut [(&mut Interface, &mut Pipe, &mut OwnedSocketSet); 2]) {
    let mut quiet = 0;
    for _ in 0..100 {
        for (i, d, s) in pairs.iter_mut() {
            i.poll(now, *d, s);
        }
        quiet = if pairs.iter().all(|(_, d, _)| d.rx.borrow().is_empty()) {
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
    let mut guest = iface(&mut dg, 1);
    guest.update_routes(|r| {
        r.add_default_ipv4_route(Ipv4Address::new(10, 0, 0, 2))
            .unwrap();
    });
    let mut server = iface(&mut ds, 2);
    server.set_any_ip(true);
    assert!(server.any_ip());
    server.update_routes(|r| {
        r.update(|routes| {
            routes
                .push(Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, 2)))
                .unwrap()
        });
    });

    // TCP buffers of 4096 octets; UDP queues of 4 datagrams of 2048
    // octets.
    let mut sg = owned(&sized(1, 1, 4096, 1, 4, 2048), &guest);
    let mut ss = owned(&sized(2, 1, 4096, 1, 4, 2048), &server);
    let listener = ss.add_tcp().unwrap();
    tcp_options(ss.tcp_mut(), listener, |o| o.ack_delay = None);
    ss.tcp_mut().listen(listener, 80.into()).unwrap();
    let client = sg.add_tcp().unwrap();
    tcp_options(sg.tcp_mut(), client, |o| o.ack_delay = None);
    sg.tcp_mut()
        .connect(
            client,
            guest.context(),
            IpEndpoint::new(SITE, 80).into(),
            10000.into(),
        )
        .unwrap();
    let resolver = ss.add_udp().unwrap();
    ss.udp_mut().bind(resolver, 53.into()).unwrap();
    let asker = sg.add_udp().unwrap();
    sg.udp_mut().bind(asker, 5000.into()).unwrap();

    let mut now = 0;
    for _ in 0..4 {
        settle(
            Instant::from_millis(now),
            &mut [
                (&mut guest, &mut dg, &mut sg),
                (&mut server, &mut ds, &mut ss),
            ],
        );
    }
    let accepted = ss.tcp().status(listener).unwrap();
    assert_eq!(accepted.state, tcp::State::Established);
    assert_eq!(accepted.local, Some(IpEndpoint::new(SITE, 80).into()));
    assert_eq!(
        sg.tcp().status(client).unwrap().remote,
        Some(IpEndpoint::new(SITE, 80).into())
    );
    ss.tcp_mut()
        .send_slice(listener, b"hello from the site")
        .unwrap();

    sg.udp_mut()
        .send_slice(asker, b"query", &IpEndpoint::new(SITE, 53).into())
        .unwrap();
    now += 1;
    settle(
        Instant::from_millis(now),
        &mut [
            (&mut guest, &mut dg, &mut sg),
            (&mut server, &mut ds, &mut ss),
        ],
    );
    let mut sink = [0; 64];
    let n = sg.tcp_mut().recv_slice(client, &mut sink).unwrap();
    assert_eq!(&sink[..n], b"hello from the site");

    let (n, meta) = ss.udp_mut().recv_slice(resolver, &mut sink).unwrap();
    assert_eq!(&sink[..n], b"query");
    assert_eq!(meta.local, Some(SITE_ADDRESS));
    let mut reply = meta;
    reply.local = Some(SITE_ADDRESS);
    ss.udp_mut()
        .send_slice(resolver, b"answer", &reply)
        .unwrap();
    now += 1;
    settle(
        Instant::from_millis(now),
        &mut [
            (&mut guest, &mut dg, &mut sg),
            (&mut server, &mut ds, &mut ss),
        ],
    );
    let (n, meta) = sg.udp_mut().recv_slice(asker, &mut sink).unwrap();
    assert_eq!(&sink[..n], b"answer");
    assert_eq!(meta.remote, IpEndpoint::new(SITE, 53).into());
}

#[test]
fn any_ip_serves_a_site_address_over_ip() {
    serve_as_site(Medium::Ip);
}

#[test]
fn any_ip_serves_a_site_address_over_ethernet() {
    serve_as_site(Medium::Ethernet);
}
