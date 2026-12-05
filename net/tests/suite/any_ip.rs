//! One interface answering as many addresses under AnyIP: a guest on the
//! link reaches 198.51.100.5 through its default route, the server holds
//! only 10.0.0.2 with a route 0.0.0.0/0 through that address, and answers
//! over TCP and UDP from the address it was sent to.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::{Interface, Route, SocketSet};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::{tcp, udp};
use fictionet_net::time::Instant;
use fictionet_net::wire::{
    EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint, Ipv4Address,
};

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

struct Pipe {
    rx: Shared,
    tx: Shared,
    medium: Medium,
    sent: Rc<RefCell<usize>>,
}

struct Rx(Vec<u8>);
struct Tx(Shared, Rc<RefCell<usize>>);

impl RxToken for Rx {
    fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
        f(&self.0)
    }
}

impl TxToken for Tx {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
        let mut packet = vec![0; len];
        let r = f(&mut packet);
        *self.1.borrow_mut() += 1;
        assert!(*self.1.borrow() < 100_000, "runaway sending");
        self.0.borrow_mut().push_back(packet);
        r
    }
}

impl Device for Pipe {
    type RxToken<'a> = Rx;
    type TxToken<'a> = Tx;
    fn receive(&mut self, _: Instant) -> Option<(Rx, Tx)> {
        let p = self.rx.borrow_mut().pop_front()?;
        Some((Rx(p), Tx(self.tx.clone(), self.sent.clone())))
    }
    fn transmit(&mut self, _: Instant) -> Option<Tx> {
        Some(Tx(self.tx.clone(), self.sent.clone()))
    }
    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = self.medium;
        caps.max_transmission_unit = match self.medium {
            Medium::Ethernet => 1514,
            _ => 1500,
        };
        caps
    }
}

const SITE: IpAddress = IpAddress::v4(198, 51, 100, 5);

fn iface(device: &mut Pipe, last: u8) -> Interface {
    let hardware = match device.medium {
        Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last])),
        _ => HardwareAddress::Ip,
    };
    let mut iface = Interface::new(
        super::config_of(hardware, u64::from(last)),
        device,
        Instant::from_millis(0),
    );
    iface.update_ip_addrs(|a| {
        a.push(IpCidr::new(IpAddress::v4(10, 0, 0, last), 24))
            .unwrap()
    });
    iface
}

fn settle(now: Instant, pairs: &mut [(&mut Interface, &mut Pipe, &mut SocketSet<'static>); 2]) {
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
        rx: x.clone(),
        tx: y.clone(),
        medium,
        sent: n.clone(),
    };
    let mut ds = Pipe {
        rx: y,
        tx: x,
        medium,
        sent: n,
    };
    let mut guest = iface(&mut dg, 1);
    guest
        .routes_mut()
        .add_default_ipv4_route(Ipv4Address::new(10, 0, 0, 2))
        .unwrap();
    let mut server = iface(&mut ds, 2);
    server.set_any_ip(true);
    assert!(server.any_ip());
    server.routes_mut().update(|routes| {
        routes
            .push(Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, 2)))
            .unwrap()
    });

    let tcp_socket = || {
        let mut s = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0; 4096]),
            tcp::SocketBuffer::new(vec![0; 4096]),
        );
        s.set_ack_delay(None);
        s
    };
    let udp_socket = |port| {
        let meta = || vec![udp::PacketMetadata::EMPTY; 4];
        let mut s = udp::Socket::new(
            udp::PacketBuffer::new(meta(), vec![0; 2048]),
            udp::PacketBuffer::new(meta(), vec![0; 2048]),
        );
        s.bind(port).unwrap();
        s
    };
    let mut sg = SocketSet::new(vec![]);
    let mut ss = SocketSet::new(vec![]);
    let mut listener = tcp_socket();
    listener.listen(80).unwrap();
    let listener = ss.add(listener);
    let mut client = tcp_socket();
    client.connect(guest.context(), (SITE, 80), 10000).unwrap();
    let client = sg.add(client);
    let resolver = ss.add(udp_socket(53));
    let asker = sg.add(udp_socket(5000));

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
    let accepted = ss.get::<tcp::Socket<'_>>(listener);
    assert_eq!(accepted.state(), tcp::State::Established);
    assert_eq!(accepted.local_endpoint(), Some(IpEndpoint::new(SITE, 80)));
    assert_eq!(
        sg.get::<tcp::Socket<'_>>(client).remote_endpoint(),
        Some(IpEndpoint::new(SITE, 80))
    );
    ss.get_mut::<tcp::Socket<'_>>(listener)
        .send_slice(b"hello from the site")
        .unwrap();

    sg.get_mut::<udp::Socket<'_>>(asker)
        .send_slice(b"query", (SITE, 53))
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
    let n = sg
        .get_mut::<tcp::Socket<'_>>(client)
        .recv_slice(&mut sink)
        .unwrap();
    assert_eq!(&sink[..n], b"hello from the site");

    let (n, meta) = ss
        .get_mut::<udp::Socket<'_>>(resolver)
        .recv_slice(&mut sink)
        .unwrap();
    assert_eq!(&sink[..n], b"query");
    assert_eq!(meta.local_address, Some(SITE));
    let mut reply = meta;
    reply.local_address = Some(SITE);
    ss.get_mut::<udp::Socket<'_>>(resolver)
        .send_slice(b"answer", reply)
        .unwrap();
    now += 1;
    settle(
        Instant::from_millis(now),
        &mut [
            (&mut guest, &mut dg, &mut sg),
            (&mut server, &mut ds, &mut ss),
        ],
    );
    let (n, meta) = sg
        .get_mut::<udp::Socket<'_>>(asker)
        .recv_slice(&mut sink)
        .unwrap();
    assert_eq!(&sink[..n], b"answer");
    assert_eq!(meta.endpoint, IpEndpoint::new(SITE, 53));
}

#[test]
fn any_ip_serves_a_site_address_over_ip() {
    serve_as_site(Medium::Ip);
}

#[test]
fn any_ip_serves_a_site_address_over_ethernet() {
    serve_as_site(Medium::Ethernet);
}
