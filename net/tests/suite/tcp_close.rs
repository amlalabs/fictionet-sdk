//! The TCP socket's readiness calls around connection teardown, through
//! the whole stack on an in-memory link.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::{Interface, InvalidHandle, OwnedSocketSet, TcpHandle};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp;
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint};

use super::memory::{owned, tcp_only, tcp_options};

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

struct World {
    a: Interface,
    b: Interface,
    da: Pipe,
    db: Pipe,
    sa: OwnedSocketSet,
    sb: OwnedSocketSet,
    client: TcpHandle,
    server: TcpHandle,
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
        let mut a = iface(&mut da, 1);
        let b = iface(&mut db, 2);
        let mut sa = owned(&tcp_only(1, 2, 65535), &a);
        let mut sb = owned(&tcp_only(2, 1, 65535), &b);
        let server = sb.add_tcp().unwrap();
        tcp_options(sb.tcp_mut(), server, |o| o.ack_delay = None);
        sb.tcp_mut().listen(server, 80.into()).unwrap();
        let client = sa.add_tcp().unwrap();
        tcp_options(sa.tcp_mut(), client, |o| o.ack_delay = None);
        let remote = IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 80);
        sa.tcp_mut()
            .connect(client, a.context(), remote.into(), 10000.into())
            .unwrap();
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
    assert_eq!(w.sa.tcp_mut().send_slice(w.client, &[7; 100]).unwrap(), 100);
    w.sa.tcp_mut().close(w.client).unwrap();
    w.settle();
    assert_eq!(
        w.sb.tcp().status(w.server).unwrap().state,
        tcp::State::CloseWait
    );
    w.now += 1;
    w.sb.tcp_mut().close(w.server).unwrap();
    w.settle();
    let status = w.sb.tcp().status(w.server).unwrap();
    assert_eq!(status.state, tcp::State::Closed);
    let mut sink = [0u8; 200];
    let read = w.sb.tcp_mut().recv_slice(w.server, &mut sink);
    assert_eq!(
        status.can_recv,
        read.is_ok(),
        "can_recv {} but recv_slice {:?}",
        status.can_recv,
        read
    );
    assert_eq!(
        status.may_recv,
        read.is_ok(),
        "may_recv {} but recv_slice {:?}",
        status.may_recv,
        read
    );
}

#[test]
fn release_tcp_sends_fin_and_frees_an_unopened_slot() {
    let mut w = World::new(Medium::Ip);
    let spare = w.sa.add_tcp().unwrap();
    let row = w.sa.tcp_row(spare).unwrap();
    w.sa.release_tcp(spare).unwrap();
    let again = w.sa.add_tcp().unwrap();
    assert_eq!(
        w.sa.tcp_row(again),
        Ok(row),
        "the unopened row is free at once"
    );
    assert_eq!(w.sa.tcp().status(again).unwrap().state, tcp::State::Closed);

    w.sa.release_tcp(w.client).unwrap();
    assert!(matches!(w.sa.tcp().status(w.client), Err(InvalidHandle)));
    assert!(w.sa.tcp().status(again).is_ok());
    w.settle();
    assert_eq!(
        w.sb.tcp().status(w.server).unwrap().state,
        tcp::State::CloseWait
    );
}

#[test]
fn release_tcp_keeps_the_row_until_its_fin_wait_deadline() {
    let mut w = World::new(Medium::Ip);
    let client_row = w.sa.tcp_row(w.client).unwrap();
    w.sa.tcp_mut().close(w.client).unwrap();
    w.settle();
    assert_eq!(
        w.sa.tcp().status(w.client).unwrap().state,
        tcp::State::FinWait2
    );

    w.now = 61_000;
    w.sb.tcp_mut().send_slice(w.server, &[17]).unwrap();
    w.settle();
    let mut data = [0];
    assert_eq!(w.sa.tcp_mut().recv_slice(w.client, &mut data).unwrap(), 1);
    assert_eq!(data, [17]);

    // The release takes the moment of the set's last poll.
    w.now = 70_000;
    w.settle();
    w.sa.release_tcp(w.client).unwrap();
    assert!(matches!(w.sa.tcp().status(w.client), Err(InvalidHandle)));

    w.now = 129_999;
    w.settle();
    let spare = w.sa.add_tcp().unwrap();
    assert_ne!(w.sa.tcp_row(spare), Ok(client_row));
    w.now += 1;
    w.settle();
    let again = w.sa.add_tcp().unwrap();
    assert_eq!(w.sa.tcp_row(again), Ok(client_row));
}
