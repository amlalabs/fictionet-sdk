//! The TCP socket's readiness calls around connection teardown, through
//! the whole stack on an in-memory link.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::{Interface, SocketHandle, SocketSet};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::tcp;
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr};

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

struct World {
    a: Interface,
    b: Interface,
    da: Pipe,
    db: Pipe,
    sa: SocketSet<'static>,
    sb: SocketSet<'static>,
    client: SocketHandle,
    server: SocketHandle,
    now: i64,
}

impl World {
    fn new(medium: Medium) -> Self {
        let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let n = Rc::new(RefCell::new(0));
        let mut da = Pipe {
            rx: x.clone(),
            tx: y.clone(),
            medium,
            sent: n.clone(),
        };
        let mut db = Pipe {
            rx: y,
            tx: x,
            medium,
            sent: n,
        };
        let mut a = iface(&mut da, 1);
        let b = iface(&mut db, 2);
        let mut sa = SocketSet::new(vec![]);
        let mut sb = SocketSet::new(vec![]);
        let mut s = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0; 65535]),
            tcp::SocketBuffer::new(vec![0; 65535]),
        );
        s.set_ack_delay(None);
        s.listen(80).unwrap();
        let server = sb.add(s);
        let mut c = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0; 65535]),
            tcp::SocketBuffer::new(vec![0; 65535]),
        );
        c.set_ack_delay(None);
        c.connect(a.context(), (IpAddress::v4(10, 0, 0, 2), 80), 10000)
            .unwrap();
        let client = sa.add(c);
        let mut w = World {
            a,
            b,
            da,
            db,
            sa,
            sb,
            client,
            server,
            now: 0,
        };
        for _ in 0..4 {
            w.settle();
        }
        w
    }

    fn settle(&mut self) {
        let now = Instant::from_millis(self.now);
        for _ in 0..100 {
            self.a.poll(now, &mut self.da, &mut self.sa);
            self.b.poll(now, &mut self.db, &mut self.sb);
            if self.da.rx.borrow().is_empty() && self.db.rx.borrow().is_empty() {
                return;
            }
        }
        panic!("the link never went quiet");
    }
}

/// The server leaves 100 octets unread, closes in CLOSE-WAIT, and the ACK
/// of its FIN ends the connection (LAST-ACK to CLOSED). In CLOSED a
/// RECEIVE is refused (RFC 9293 section 3.10.3, CLOSED STATE: "error:
/// connection does not exist"), so the socket must not answer that it can
/// receive.
#[test]
fn closed_socket_with_unread_data_does_not_claim_it_can_receive() {
    let mut w = World::new(Medium::Ip);
    w.now += 1;
    {
        let c = w.sa.get_mut::<tcp::Socket<'_>>(w.client);
        assert_eq!(c.send_slice(&[7; 100]).unwrap(), 100);
        c.close();
    }
    w.settle();
    assert_eq!(
        w.sb.get::<tcp::Socket<'_>>(w.server).state(),
        tcp::State::CloseWait
    );
    w.now += 1;
    w.sb.get_mut::<tcp::Socket<'_>>(w.server).close();
    w.settle();
    let s = w.sb.get_mut::<tcp::Socket<'_>>(w.server);
    assert_eq!(s.state(), tcp::State::Closed);
    let mut sink = [0u8; 200];
    let read = s.recv_slice(&mut sink);
    assert_eq!(
        s.can_recv(),
        read.is_ok(),
        "can_recv {} but recv_slice {:?}",
        s.can_recv(),
        read
    );
    assert_eq!(
        s.may_recv(),
        read.is_ok(),
        "may_recv {} but recv_slice {:?}",
        s.may_recv(),
        read
    );
}

fn spare_tcp_socket() -> tcp::Socket<'static> {
    tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 128]),
        tcp::SocketBuffer::new(vec![0; 128]),
    )
}

#[test]
fn release_tcp_sends_fin_and_frees_an_unopened_slot() {
    let mut w = World::new(Medium::Ip);
    let spare = w.sa.add(spare_tcp_socket());
    w.sa.release_tcp(spare, Instant::from_millis(w.now));
    assert_eq!(w.sa.add(spare_tcp_socket()), spare);
    assert_eq!(
        w.sa.get::<tcp::Socket<'_>>(spare).state(),
        tcp::State::Closed
    );

    w.sa.release_tcp(w.client, Instant::from_millis(w.now));
    assert!(!w.sa.iter().any(|(handle, _)| handle == w.client));
    assert!(w.sa.iter().any(|(handle, _)| handle == spare));
    w.settle();
    assert_eq!(
        w.sb.get::<tcp::Socket<'_>>(w.server).state(),
        tcp::State::CloseWait
    );
}

#[test]
fn release_tcp_keeps_the_row_until_its_fin_wait_deadline() {
    let mut w = World::new(Medium::Ip);
    w.sa.get_mut::<tcp::Socket<'_>>(w.client).close();
    w.settle();
    assert_eq!(
        w.sa.get::<tcp::Socket<'_>>(w.client).state(),
        tcp::State::FinWait2
    );

    w.now = 61_000;
    w.sb.get_mut::<tcp::Socket<'_>>(w.server)
        .send_slice(&[17])
        .unwrap();
    w.settle();
    let mut data = [0];
    assert_eq!(
        w.sa.get_mut::<tcp::Socket<'_>>(w.client)
            .recv_slice(&mut data)
            .unwrap(),
        1
    );
    assert_eq!(data, [17]);

    w.sa.release_tcp(w.client, Instant::from_millis(70_000));
    assert!(!w.sa.iter().any(|(handle, _)| handle == w.client));
    assert!(!w.sa.iter_mut().any(|(handle, _)| handle == w.client));

    w.now = 129_999;
    w.settle();
    assert_ne!(w.sa.add(spare_tcp_socket()), w.client);
    w.now += 1;
    w.settle();
    assert_eq!(w.sa.add(spare_tcp_socket()), w.client);
}
