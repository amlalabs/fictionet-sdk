//! The TCP socket's readiness calls around connection teardown, through
//! the whole stack on an in-memory link.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp;
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint};
use fictionet_net::{Error, Net, OwnedNet, TcpStream};

use super::memory::net_tcp_only;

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

fn net(device: &mut Pipe, last: u8, connections: usize) -> OwnedNet {
    let hardware = match device.medium {
        Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last])),
        _ => HardwareAddress::Ip,
    };
    let mut net = Net::builder(super::net_config_of(hardware, u64::from(last), last))
        .limits(net_tcp_only(connections, 65535))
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

/// The server's address.
fn server_end() -> IpEndpoint {
    IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 80)
}

struct World {
    a: OwnedNet,
    b: OwnedNet,
    da: Pipe,
    db: Pipe,
    client: Option<TcpStream>,
    server: TcpStream,
    now: i64,
}

impl World {
    fn new(medium: Medium) -> Self {
        let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let n = Rc::new(RefCell::new(0));
        let mut da = Pipe {
            frame: Vec::new(),
            rx: x.clone(),
            tx: y.clone(),
            medium,
            sent: n.clone(),
        };
        let mut db = Pipe {
            frame: Vec::new(),
            rx: y,
            tx: x,
            medium,
            sent: n,
        };
        let mut a = net(&mut da, 1, 2);
        let mut b = net(&mut db, 2, 1);
        let mut listener = b.listen_with(80, |o| o.ack_delay = None).unwrap();
        let client = a
            .connect_with(server_end(), 10000, |o| o.ack_delay = None)
            .unwrap();
        let now = Instant::from_millis(0);
        let mut server = None;
        for _ in 0..4 {
            settle(&mut a, &mut da, &mut b, &mut db, now);
            if server.is_none() {
                server = b.accept(&mut listener).unwrap();
            }
        }
        // One listen, one connection: the listener takes no other.
        b.close(listener).unwrap();
        World {
            a,
            b,
            da,
            db,
            client: Some(client),
            server: server.expect("the handshake is done"),
            now: 0,
        }
    }

    fn settle(&mut self) {
        let now = Instant::from_millis(self.now);
        settle(&mut self.a, &mut self.da, &mut self.b, &mut self.db, now);
    }
}

fn settle(a: &mut OwnedNet, da: &mut Pipe, b: &mut OwnedNet, db: &mut Pipe, now: Instant) {
    for _ in 0..100 {
        a.poll(now, da);
        b.poll(now, db);
        if da.rx.borrow().is_empty() && db.rx.borrow().is_empty() {
            return;
        }
    }
    panic!("the link never went quiet");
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
    let client = w.client.take().unwrap();
    assert_eq!(w.a.tcp_mut(&client).send(&[7; 100]).unwrap(), 100);
    w.a.tcp_mut(&client).shutdown().unwrap();
    w.settle();
    assert_eq!(
        w.b.tcp(&w.server).status().unwrap().state,
        tcp::State::CloseWait
    );
    w.now += 1;
    w.b.tcp_mut(&w.server).shutdown().unwrap();
    w.settle();
    let status = w.b.tcp(&w.server).status().unwrap();
    assert_eq!(status.state, tcp::State::Closed);
    let mut sink = [0u8; 200];
    let read = w.b.tcp_mut(&w.server).recv(&mut sink);
    assert_eq!(
        status.can_recv,
        read.is_ok(),
        "can_recv {} but recv {:?}",
        status.can_recv,
        read
    );
    assert_eq!(
        status.may_recv,
        read.is_ok(),
        "may_recv {} but recv {:?}",
        status.may_recv,
        read
    );
}

#[test]
fn release_tcp_sends_fin_and_frees_an_unopened_slot() {
    let mut w = World::new(Medium::Ip);
    // A row taken and never opened: the set's own calls, as `Net` opens
    // every socket it adds.
    let (_, sockets) = w.a.split();
    let spare = sockets.add_tcp().unwrap();
    let row = sockets.tcp_row(spare).unwrap();
    sockets.release_tcp(spare).unwrap();
    let again = sockets.add_tcp().unwrap();
    assert_eq!(
        sockets.tcp_row(again),
        Ok(row),
        "the unopened row is free at once"
    );
    assert_eq!(
        sockets.tcp().status(again).unwrap().state,
        tcp::State::Closed
    );

    // `close` releases the stream and takes its handle: no call can name
    // it after.
    let client = w.client.take().unwrap();
    w.a.close(client).unwrap();
    let (_, sockets) = w.a.split();
    assert!(sockets.tcp().status(again).is_ok());
    w.settle();
    assert_eq!(
        w.b.tcp(&w.server).status().unwrap().state,
        tcp::State::CloseWait
    );
}

#[test]
fn release_tcp_keeps_the_row_until_its_fin_wait_deadline() {
    let mut w = World::new(Medium::Ip);
    w.a.tcp_mut(w.client.as_ref().unwrap()).shutdown().unwrap();
    w.settle();
    assert_eq!(
        w.a.tcp(w.client.as_ref().unwrap()).status().unwrap().state,
        tcp::State::FinWait2
    );

    w.now = 61_000;
    w.b.tcp_mut(&w.server).send(&[17]).unwrap();
    w.settle();
    let mut data = [0];
    assert_eq!(
        w.a.tcp_mut(w.client.as_ref().unwrap())
            .recv(&mut data)
            .unwrap(),
        1
    );
    assert_eq!(data, [17]);

    // The release takes the moment of the set's last poll.
    w.now = 70_000;
    w.settle();
    let client = w.client.take().unwrap();
    w.a.close(client).unwrap();

    // Two rows: the released client's and one free. Until the deadline
    // the free one is the only one a connection can take.
    w.now = 129_999;
    w.settle();
    let spare = w.a.connect(server_end(), 0).unwrap();
    assert_eq!(
        w.a.connect(server_end(), 0).err(),
        Some(Error::Full),
        "the client's row is still held"
    );
    w.now += 1;
    w.settle();
    let again = w.a.connect(server_end(), 0);
    assert!(again.is_ok(), "the client's row is free: {:?}", again.err());
    w.a.close(spare).unwrap();
    w.a.close(again.unwrap()).unwrap();
}
