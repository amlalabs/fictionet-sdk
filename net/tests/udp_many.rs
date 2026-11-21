//! Two thousand UDP datagrams between two interfaces, each read: the IP
//! engine's identification history never fills, since every datagram is
//! sent with Don't Fragment set, as smoltcp sends it.

#![allow(
    missing_docs,
    elided_lifetimes_in_paths,
    clippy::all,
    clippy::pedantic,
    clippy::nursery
)]
use fictionet_net::iface::{Config, Interface, SocketSet};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::udp;
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr};
use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;
type Queue = Rc<RefCell<VecDeque<Vec<u8>>>>;

/// One end of an in-memory IP link.
pub struct Pipe {
    rx: Queue,
    tx: Queue,
}

impl Pipe {
    pub fn pair() -> (Pipe, Pipe) {
        let a: Queue = Rc::default();
        let b: Queue = Rc::default();
        (
            Pipe {
                rx: a.clone(),
                tx: b.clone(),
            },
            Pipe { rx: b, tx: a },
        )
    }
}

pub struct Rx(Vec<u8>);
pub struct Tx(Queue);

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
        let packet = self.rx.borrow_mut().pop_front()?;
        Some((Rx(packet), Tx(self.tx.clone())))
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

#[test]
fn many_datagrams() {
    let (mut da, mut db) = Pipe::pair();
    let mut a = Interface::new(
        Config::new(HardwareAddress::Ip),
        &mut da,
        Instant::from_millis(0),
    );
    a.update_ip_addrs(|x| x.push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24)).unwrap());
    let mut b = Interface::new(
        Config::new(HardwareAddress::Ip),
        &mut db,
        Instant::from_millis(0),
    );
    b.update_ip_addrs(|x| x.push(IpCidr::new(IpAddress::v4(10, 0, 0, 2), 24)).unwrap());
    let meta = || vec![udp::PacketMetadata::EMPTY; 8];
    let mut sa = SocketSet::new(vec![]);
    let mut sb = SocketSet::new(vec![]);
    let mut ua = udp::Socket::new(
        udp::PacketBuffer::new(meta(), vec![0; 8192]),
        udp::PacketBuffer::new(meta(), vec![0; 8192]),
    );
    ua.bind(5000).unwrap();
    let mut ub = udp::Socket::new(
        udp::PacketBuffer::new(meta(), vec![0; 8192]),
        udp::PacketBuffer::new(meta(), vec![0; 8192]),
    );
    ub.bind(5001).unwrap();
    let ha = sa.add(ua);
    let hb = sb.add(ub);
    let mut sink = vec![0u8; 9000];
    for i in 0..2000i64 {
        let now = Instant::from_millis(i);
        sa.get_mut::<udp::Socket>(ha)
            .send_slice(&[7; 64], (IpAddress::v4(10, 0, 0, 2), 5001))
            .unwrap();
        for _ in 0..3 {
            a.poll(now, &mut da, &mut sa);
            b.poll(now, &mut db, &mut sb);
        }
        let r = sb.get_mut::<udp::Socket>(hb).recv_slice(&mut sink);
        assert!(r.is_ok(), "iteration {i}: {r:?}");
    }
}
