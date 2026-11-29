//! TCP over a link whose MTU is below 1500 octets: no segment is larger than
//! the link carries (RFC 9293 section 3.7.1: the effective send MSS is at
//! most MMS_S less the headers, and MMS_S follows the link MTU).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::{Config, Interface, SocketHandle, SocketSet};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::tcp;
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv6Address};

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
    let mut iface = Interface::new(Config::new(hardware), device, Instant::from_millis(0));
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
    let mut w = World::new(Medium::Ip, 1000);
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

/// The MSS option of the client's SYN on a bare IP link of MTU `mtu`.
fn syn_mss(mtu: usize, remote: IpAddress) -> Option<u16> {
    let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
    let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
    let mut da = Pipe {
        rx: x,
        tx: y.clone(),
        medium: Medium::Ip,
        mtu,
        sent: Rc::new(RefCell::new(0)),
    };
    let mut a = iface(&mut da, 1);
    if matches!(remote, IpAddress::Ipv6(_)) {
        a.update_ip_addrs(|addrs| {
            let local = IpAddress::Ipv6(Ipv6Address::new(0xfe80, 0, 0, 0, 0, 0, 0, 1));
            addrs.push(IpCidr::new(local, 64)).unwrap();
        });
    }
    let mut sa = SocketSet::new(vec![]);
    let mut c = tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 65535]),
        tcp::SocketBuffer::new(vec![0; 65535]),
    );
    c.connect(a.context(), (remote, 80), 10000).unwrap();
    sa.add(c);
    a.poll(Instant::from_millis(0), &mut da, &mut sa);
    let syn = y.borrow_mut().pop_front().expect("a SYN left");
    offered_mss(&syn, 0x02)
}

fn offered_mss(packet: &[u8], flags: u8) -> Option<u16> {
    let ip_header = if packet[0] >> 4 == 6 {
        40
    } else {
        usize::from(packet[0] & 0x0f) * 4
    };
    let tcp = &packet[ip_header..];
    assert_eq!(tcp[13] & 0x12, flags);
    let options = &tcp[20..usize::from(tcp[12] >> 4) * 4];
    let mut i = 0;
    while i < options.len() {
        match options[i] {
            0 => break,
            1 => i += 1,
            2 => return Some(u16::from_be_bytes([options[i + 2], options[i + 3]])),
            _ => i += usize::from(options[i + 1]).max(2),
        }
    }
    None
}

/// DST round 7, from round 6 stress seed 6104473: on a 1280-octet device
/// ours's IPv4 SYNs advertise MSS 1460 (the TCP layer's fixed `MSS_V4`),
/// though the device takes no IPv4 packet over 1280 octets, so a peer on a
/// wider link sends segments the host cannot receive. RFC 9293 section
/// 3.7.1 derives the MSS option from the largest datagram the host can
/// receive (MMS_R less twenty); Linux advertises the route's MTU less 40
/// (`tcp_advertise_mss` -> `ipv4_default_advmss`: 960 on a 1000-octet
/// link, 8960 on a 9000-octet one).
#[test]
fn the_syn_advertises_the_mss_of_a_link_below_1500() {
    assert_eq!(syn_mss(1000, IpAddress::v4(10, 0, 0, 2)), Some(960));
}

/// The same on a 9000-octet link: Linux advertises 8960, ours 1460.
#[test]
fn the_syn_advertises_the_mss_of_a_jumbo_link() {
    assert_eq!(syn_mss(9000, IpAddress::v4(10, 0, 0, 2)), Some(8960));
}

/// Control: on a 1500-octet link the SYN advertises 1460.
#[test]
fn the_syn_advertises_1460_on_a_1500_link() {
    assert_eq!(syn_mss(1500, IpAddress::v4(10, 0, 0, 2)), Some(1460));
}

#[test]
fn the_ipv6_syn_uses_the_device_mtu() {
    let remote = IpAddress::Ipv6(Ipv6Address::new(0xfe80, 0, 0, 0, 0, 0, 0, 2));
    assert_eq!(syn_mss(1500, remote), Some(1440));
    assert_eq!(syn_mss(9000, remote), Some(8940));
}

#[test]
fn the_syn_ack_uses_the_device_mtu() {
    let mut w = World::opening(Medium::Ip, 1000);
    let now = Instant::from_millis(w.now);
    w.a.poll(now, &mut w.da, &mut w.sa);
    w.b.poll(now, &mut w.db, &mut w.sb);
    let syn_ack = w.da.rx.borrow_mut().pop_front().expect("a SYN,ACK left");
    assert_eq!(offered_mss(&syn_ack, 0x12), Some(960));
}
