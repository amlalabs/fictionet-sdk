//! A port keeps listening after its listening sockets become connections:
//! the set keeps a listener record for it, a SYN with no socket in LISTEN
//! gets a SYN cookie, and the cookie's ACK opens in the next socket the
//! user sets listening on the port.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::{Config, Interface, SocketHandle, SocketSet};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::tcp;
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr};

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

struct Pipe {
    rx: Shared,
    tx: Shared,
}

struct Rx(Vec<u8>);
struct Tx(Shared);

impl RxToken for Rx {
    fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
        f(&self.0)
    }
}

impl TxToken for Tx {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
        let mut packet = vec![0; len];
        let r = f(&mut packet);
        self.0.borrow_mut().push_back(packet);
        r
    }
}

impl Device for Pipe {
    type RxToken<'a> = Rx;
    type TxToken<'a> = Tx;
    fn receive(&mut self, _: Instant) -> Option<(Rx, Tx)> {
        let p = self.rx.borrow_mut().pop_front()?;
        Some((Rx(p), Tx(self.tx.clone())))
    }
    fn transmit(&mut self, _: Instant) -> Option<Tx> {
        Some(Tx(self.tx.clone()))
    }
    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = Medium::Ip;
        caps.max_transmission_unit = 1500;
        caps
    }
}

fn iface(device: &mut Pipe, last: u8) -> Interface {
    let mut iface = Interface::new(
        Config::new(HardwareAddress::Ip),
        device,
        Instant::from_millis(0),
    );
    iface.update_ip_addrs(|a| {
        a.push(IpCidr::new(IpAddress::v4(10, 0, 0, last), 24))
            .unwrap()
    });
    iface
}

fn socket() -> tcp::Socket<'static> {
    let mut s = tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 8192]),
        tcp::SocketBuffer::new(vec![0; 8192]),
    );
    s.set_ack_delay(None);
    s
}

/// Clients on A (10.0.0.1), the server on B (10.0.0.2).
struct World {
    a: Interface,
    b: Interface,
    da: Pipe,
    db: Pipe,
    sa: SocketSet<'static>,
    sb: SocketSet<'static>,
    now: i64,
}

impl World {
    fn new() -> Self {
        let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let mut da = Pipe {
            rx: x.clone(),
            tx: y.clone(),
        };
        let mut db = Pipe { rx: y, tx: x };
        let a = iface(&mut da, 1);
        let b = iface(&mut db, 2);
        World {
            a,
            b,
            da,
            db,
            sa: SocketSet::new(vec![]),
            sb: SocketSet::new(vec![]),
            now: 0,
        }
    }

    fn listen(&mut self, port: u16) -> SocketHandle {
        let mut s = socket();
        s.listen(port).unwrap();
        self.sb.add(s)
    }

    fn connect(&mut self, local: u16) -> SocketHandle {
        let mut c = socket();
        c.connect(self.a.context(), (IpAddress::v4(10, 0, 0, 2), 80), local)
            .unwrap();
        self.sa.add(c)
    }

    fn settle(&mut self) {
        for _ in 0..200 {
            self.now += 1;
            let now = Instant::from_millis(self.now);
            self.a.poll(now, &mut self.da, &mut self.sa);
            self.b.poll(now, &mut self.db, &mut self.sb);
            if self.da.rx.borrow().is_empty() && self.db.rx.borrow().is_empty() {
                return;
            }
        }
        panic!("the link never went quiet");
    }

    /// Runs the clock on by `ms` in 50 ms steps.
    fn run(&mut self, ms: i64) {
        let end = self.now + ms;
        while self.now < end {
            self.now += 49;
            self.settle();
        }
    }

    fn client(&self, h: SocketHandle) -> tcp::State {
        self.sa.get::<tcp::Socket<'_>>(h).state()
    }

    fn server(&self, h: SocketHandle) -> tcp::State {
        self.sb.get::<tcp::Socket<'_>>(h).state()
    }
}

/// The client `c` sends `data`; the server socket `s` receives it.
fn carries(w: &mut World, c: SocketHandle, s: SocketHandle, data: &[u8]) {
    assert_eq!(
        w.sa.get_mut::<tcp::Socket<'_>>(c).send_slice(data).unwrap(),
        data.len()
    );
    w.run(3000);
    let mut sink = [0; 64];
    let n =
        w.sb.get_mut::<tcp::Socket<'_>>(s)
            .recv_slice(&mut sink)
            .unwrap();
    assert_eq!(&sink[..n], data);
}

#[test]
fn a_port_keeps_listening_after_its_one_socket_is_taken() {
    let mut w = World::new();
    let s1 = w.listen(80);
    let c1 = w.connect(10001);
    w.settle();
    assert_eq!(w.server(s1), tcp::State::Established);
    assert_eq!(w.client(c1), tcp::State::Established);
    // No socket of the server listens now, but the port does: the SYN is
    // answered, not refused.
    let c2 = w.connect(10002);
    w.settle();
    assert_eq!(w.client(c2), tcp::State::Established, "SYN refused");
    // The next socket set listening on the port takes the connection.
    let s2 = w.listen(80);
    carries(&mut w, c2, s2, b"second");
    assert_eq!(w.server(s2), tcp::State::Established);
    assert_eq!(w.client(c2), tcp::State::Established);
    // And the port still listens after that.
    let c3 = w.connect(10003);
    let s3 = w.listen(80);
    w.settle();
    carries(&mut w, c3, s3, b"third");
}

#[test]
fn many_sockets_listen_on_one_port() {
    let mut w = World::new();
    let servers: Vec<_> = (0..3).map(|_| w.listen(80)).collect();
    let clients: Vec<_> = (0..3).map(|i| w.connect(20000 + i)).collect();
    w.settle();
    for (i, (&c, &s)) in clients.iter().zip(&servers).enumerate() {
        assert_eq!(w.client(c), tcp::State::Established, "client {i}");
        assert_eq!(w.server(s), tcp::State::Established, "server {i}");
    }
    for (i, &c) in clients.iter().enumerate() {
        let local = w.sa.get::<tcp::Socket<'_>>(c).local_endpoint().unwrap();
        let taken = servers
            .iter()
            .filter(|&&s| w.sb.get::<tcp::Socket<'_>>(s).remote_endpoint() == Some(local))
            .count();
        assert_eq!(taken, 1, "client {i} has one server socket");
    }
}

#[test]
fn a_full_queue_answers_with_cookies_and_the_next_listen_takes_them() {
    let mut w = World::new();
    let s1 = w.listen(80);
    // Three SYNs in one poll: the one listening socket takes the first,
    // the others get cookies.
    let clients: Vec<_> = (0..3).map(|i| w.connect(30000 + i)).collect();
    w.settle();
    for (i, &c) in clients.iter().enumerate() {
        assert_eq!(w.client(c), tcp::State::Established, "client {i}");
    }
    assert_eq!(w.server(s1), tcp::State::Established);
    let mut taken = 0;
    for (i, &c) in clients.iter().enumerate() {
        let local = w.sa.get::<tcp::Socket<'_>>(c).local_endpoint().unwrap();
        if w.sb.get::<tcp::Socket<'_>>(s1).remote_endpoint() == Some(local) {
            continue;
        }
        let s = w.listen(80);
        carries(&mut w, c, s, &[b'a' + i as u8; 5]);
        taken += 1;
    }
    assert_eq!(taken, 2);
}

#[test]
fn a_listen_on_an_overlapping_other_bound_is_refused_while_the_port_listens() {
    let mut w = World::new();
    let s1 = w.listen(80);
    let c1 = w.connect(10001);
    w.settle();
    assert_eq!(w.server(s1), tcp::State::Established);
    let _ = c1;
    // The port listens on every address; a socket listening on one of them
    // conflicts (RFC 9293 MUST-42 lets no two listeners overlap).
    let mut s = socket();
    s.listen((IpAddress::v4(10, 0, 0, 2), 80)).unwrap();
    let s2 = w.sb.add(s);
    assert_eq!(w.server(s2), tcp::State::Closed);
}
