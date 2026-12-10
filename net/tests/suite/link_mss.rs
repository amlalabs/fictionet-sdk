//! TCP over a link whose MTU is below 1500 octets: no segment is larger than
//! the link carries (RFC 9293 section 3.7.1: the effective send MSS is at
//! most MMS_S less the headers, and MMS_S follows the link MTU).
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
    mtu: usize,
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
        caps.max_transmission_unit = self.mtu;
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
    fn new(medium: Medium, mtu: usize) -> Self {
        let mut w = Self::opening(medium, mtu);
        for _ in 0..4 {
            w.settle();
        }
        w
    }

    fn opening(medium: Medium, mtu: usize) -> Self {
        let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let n = Rc::new(RefCell::new(0));
        let mut da = Pipe {
            rx: x.clone(),
            tx: y.clone(),
            medium,
            mtu,
            sent: n.clone(),
        };
        let mut db = Pipe {
            rx: y,
            tx: x,
            medium,
            mtu,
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
        Self {
            a,
            b,
            da,
            db,
            sa,
            sb,
            client,
            server,
            now: 0,
        }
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

#[test]
fn tcp_segments_fit_a_link_below_1500() {
    // A bare IP link of MTU 1000: MMS_S is 980 octets for IPv4 (RFC 9293
    // 3.7.1, RFC 1122 3.3.1), so no TCP segment may carry more than 960
    // octets of data, and 5000 octets still arrive.
    carries_5000_octets(Medium::Ip, 1000);
}

#[test]
fn tcp_segments_fit_an_ethernet_link_below_1500() {
    // The same over Ethernet, frames of at most 1014 octets: an IP MTU of
    // 1000. IP refuses a segment larger than that as too large, and TCP
    // recomputes its send MSS from the path's MTU IP gives with the
    // refusal (RFC 1191 section 6.4, RFC 8201 section 5.4).
    carries_5000_octets(Medium::Ethernet, 1014);
}

#[test]
fn tcp_carries_data_over_a_9000_octet_ethernet_link() {
    // Ethernet frames of up to 9014 octets: an IP MTU of 9000. Each end
    // offers an MSS no larger than what it can receive (RFC 9293 3.7.1,
    // MUST-67: at most MMS_R - 20, MMS_R the largest transport message it
    // can receive and reassemble), so a segment of the size the server
    // offered reaches it. DST seed 300001415053 (MTU 9000): the server
    // offered 8960, dropped the 3702-octet frame of a 3648-octet segment,
    // and never acknowledged it.
    carries_5000_octets(Medium::Ethernet, 9014);
}

fn carries_5000_octets(medium: Medium, mtu: usize) {
    let mut w = World::new(medium, mtu);
    let data: Vec<u8> = (0..5000).map(|i| i as u8).collect();
    let mut sink = vec![0; 65535];
    let mut got = Vec::new();
    let mut sent = 0;
    for _ in 0..100 {
        w.now += 10;
        if sent < data.len() {
            sent +=
                w.sa.get_mut::<tcp::Socket<'_>>(w.client)
                    .send_slice(&data[sent..])
                    .unwrap();
        }
        w.settle();
        if let Ok(n) =
            w.sb.get_mut::<tcp::Socket<'_>>(w.server)
                .recv_slice(&mut sink)
        {
            got.extend_from_slice(&sink[..n]);
        }
        if got.len() == data.len() {
            break;
        }
    }
    assert_eq!(got, data);
}

/// The MSS option in a bare IPv4 TCP packet, checking the handshake flags.
fn offered_mss(packet: &[u8], flags: u8) -> Option<u16> {
    let ip_header = usize::from(packet[0] & 0x0f) * 4;
    let tcp = &packet[ip_header..];
    assert_eq!(tcp[13] & 0x12, flags);
    let header_end = usize::from(tcp[12] >> 4) * 4;
    fictionet_proto_tcp::segment::options(&tcp[20..header_end])
        .unwrap()
        .mss
}

#[test]
fn both_ends_advertise_the_ipv4_device_mss() {
    for (mtu, mss) in [
        (68, 28),
        (575, 535),
        (1000, 960),
        (1500, 1460),
        (9000, 8960),
    ] {
        let mut w = World::opening(Medium::Ip, mtu);
        let now = Instant::from_millis(w.now);
        w.a.poll(now, &mut w.da, &mut w.sa);
        assert_eq!(offered_mss(&w.db.rx.borrow()[0], 0x02), Some(mss), "{mtu}");
        w.b.poll(now, &mut w.db, &mut w.sb);
        assert_eq!(offered_mss(&w.da.rx.borrow()[0], 0x12), Some(mss), "{mtu}");
    }
}
