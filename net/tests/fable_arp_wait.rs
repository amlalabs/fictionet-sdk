//! Regression tests for `Layer::deferred`: while ARP is unresolved for an
//! on-link peer, TCP and UDP stop asking for immediate polls (`poll_at` returns
//! the lower layer's ARP retry deadline, not `now` forever), and once an ARP
//! reply arrives the deferred segment or datagram goes out promptly.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::{Config, Interface, PollResult, SocketSet};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::{tcp, udp};
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr};

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

struct Pipe {
    rx: Shared,
    tx: Shared,
    medium: Medium,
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
        caps.medium = self.medium;
        caps.max_transmission_unit = match self.medium {
            Medium::Ethernet => 1514,
            Medium::Ip => 1500,
        };
        caps
    }
}

fn pair_pipes(medium: Medium) -> (Pipe, Pipe) {
    let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
    let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
    (
        Pipe {
            rx: x.clone(),
            tx: y.clone(),
            medium,
        },
        Pipe {
            rx: y,
            tx: x,
            medium,
        },
    )
}

/// While ARP for the peer is unresolved and a SYN is owed, `poll_at` returns
/// the ARP retry deadline in the future (NOT `now` forever).
#[test]
fn poll_at_while_arp_pending() {
    let (mut da, db) = pair_pipes(Medium::Ethernet);
    let mac = EthernetAddress([0x02, 0, 0, 0, 0, 0x0a]);
    let mut a = Interface::new(
        Config::new(HardwareAddress::Ethernet(mac)),
        &mut da,
        Instant::ZERO,
    );
    a.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24))
            .unwrap();
    });
    let mut sa = SocketSet::new(vec![]);
    let mut c = tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 128]),
        tcp::SocketBuffer::new(vec![0; 128]),
    );
    c.connect(a.context(), (IpAddress::v4(10, 0, 0, 2), 80), 49152)
        .unwrap();
    let _hc = sa.add(c);
    let t = Instant::from_millis(5);
    let r0 = a.poll(t, &mut da, &mut sa);
    assert_eq!(r0, PollResult::SocketStateChanged);
    assert_eq!(db.rx.borrow().len(), 1, "first poll sends ARP request");
    let at0 = a.poll_at(t, &sa);
    assert!(
        at0.is_some_and(|w| w > t),
        "poll_at must advance to ARP retry deadline, got {at0:?} at {t:?}"
    );
    for _ in 1..6 {
        let r = a.poll(t, &mut da, &mut sa);
        assert_eq!(r, PollResult::None);
        assert_eq!(db.rx.borrow().len(), 1, "no spin frames while ARP pending");
        let at = a.poll_at(t, &sa);
        assert_eq!(
            at, at0,
            "poll_at must remain at the future ARP retry deadline"
        );
    }
}

/// Once the peer answers ARP, the deferred TCP SYN is emitted on the very next
/// poll (even at the same millisecond or a later one).
#[test]
fn arp_reply_unblocks_deferred_syn() {
    let (mut da, mut db) = pair_pipes(Medium::Ethernet);
    let mac_a = EthernetAddress([0x02, 0, 0, 0, 0, 0x0a]);
    let mac_b = EthernetAddress([0x02, 0, 0, 0, 0, 0x0b]);
    let mut a = Interface::new(
        Config::new(HardwareAddress::Ethernet(mac_a)),
        &mut da,
        Instant::ZERO,
    );
    a.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24))
            .unwrap();
    });
    let mut b = Interface::new(
        Config::new(HardwareAddress::Ethernet(mac_b)),
        &mut db,
        Instant::ZERO,
    );
    b.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 2), 24))
            .unwrap();
    });
    let mut sa = SocketSet::new(vec![]);
    let mut sb = SocketSet::new(vec![]);
    let mut c = tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 128]),
        tcp::SocketBuffer::new(vec![0; 128]),
    );
    c.connect(a.context(), (IpAddress::v4(10, 0, 0, 2), 80), 49152)
        .unwrap();
    let _hc = sa.add(c);
    let mut s = tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 128]),
        tcp::SocketBuffer::new(vec![0; 128]),
    );
    s.listen(80).unwrap();
    let hs = sb.add(s);

    let t = Instant::from_millis(5);
    let _ = a.poll(t, &mut da, &mut sa);
    assert!(a.poll_at(t, &sa).is_some_and(|w| w > t));

    // Peer B processes ARP request and emits ARP reply.
    let _ = b.poll(t, &mut db, &mut sb);
    assert_eq!(da.rx.borrow().len(), 1, "peer B sent ARP reply");

    // Host A receives ARP reply and immediately emits deferred TCP SYN.
    let _ = a.poll(t, &mut da, &mut sa);
    assert_eq!(
        db.rx.borrow().len(),
        1,
        "host A emitted deferred TCP SYN after ARP reply"
    );

    // Peer B receives SYN and moves to SynReceived.
    let _ = b.poll(t, &mut db, &mut sb);
    assert_eq!(
        sb.get::<tcp::Socket<'_>>(hs).state(),
        tcp::State::SynReceived
    );
}

/// While ARP for the peer is unresolved and a UDP datagram is queued, `poll_at`
/// returns the ARP retry deadline in the future (NOT `now` forever) and
/// repeated polls at `t` emit no extra frames.
#[test]
fn udp_poll_at_while_arp_pending() {
    let (mut da, db) = pair_pipes(Medium::Ethernet);
    let mac = EthernetAddress([0x02, 0, 0, 0, 0, 0x0a]);
    let mut a = Interface::new(
        Config::new(HardwareAddress::Ethernet(mac)),
        &mut da,
        Instant::ZERO,
    );
    a.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24))
            .unwrap();
    });
    let mut sa = SocketSet::new(vec![]);
    let mut u = udp::Socket::new(
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0; 256]),
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0; 256]),
    );
    u.bind(40000).unwrap();
    u.send_slice(b"hello", (IpAddress::v4(10, 0, 0, 2), 9000))
        .unwrap();
    let _hu = sa.add(u);
    let t = Instant::from_millis(5);
    let r0 = a.poll(t, &mut da, &mut sa);
    assert_eq!(r0, PollResult::SocketStateChanged);
    assert_eq!(db.rx.borrow().len(), 1, "first poll sends ARP request");
    let at0 = a.poll_at(t, &sa);
    assert!(
        at0.is_some_and(|w| w > t),
        "poll_at must advance to ARP retry deadline, got {at0:?} at {t:?}"
    );
    for _ in 1..6 {
        let r = a.poll(t, &mut da, &mut sa);
        assert_eq!(r, PollResult::None);
        assert_eq!(db.rx.borrow().len(), 1, "no spin frames while ARP pending");
        let at = a.poll_at(t, &sa);
        assert_eq!(
            at, at0,
            "poll_at must remain at the future ARP retry deadline"
        );
    }
}

/// Once the peer answers ARP, the deferred UDP datagram is emitted on the very
/// next poll (even at the same millisecond) and delivered to the peer socket.
#[test]
fn arp_reply_unblocks_deferred_udp() {
    let (mut da, mut db) = pair_pipes(Medium::Ethernet);
    let mac_a = EthernetAddress([0x02, 0, 0, 0, 0, 0x0a]);
    let mac_b = EthernetAddress([0x02, 0, 0, 0, 0, 0x0b]);
    let mut a = Interface::new(
        Config::new(HardwareAddress::Ethernet(mac_a)),
        &mut da,
        Instant::ZERO,
    );
    a.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24))
            .unwrap();
    });
    let mut b = Interface::new(
        Config::new(HardwareAddress::Ethernet(mac_b)),
        &mut db,
        Instant::ZERO,
    );
    b.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 2), 24))
            .unwrap();
    });
    let mut sa = SocketSet::new(vec![]);
    let mut sb = SocketSet::new(vec![]);
    let mut ua = udp::Socket::new(
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0; 256]),
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0; 256]),
    );
    ua.bind(40000).unwrap();
    ua.send_slice(b"deferred-udp", (IpAddress::v4(10, 0, 0, 2), 9000))
        .unwrap();
    let _ha = sa.add(ua);
    let mut ub = udp::Socket::new(
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0; 256]),
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0; 256]),
    );
    ub.bind(9000).unwrap();
    let hb = sb.add(ub);

    let t = Instant::from_millis(5);
    let _ = a.poll(t, &mut da, &mut sa);
    assert!(a.poll_at(t, &sa).is_some_and(|w| w > t));

    // Peer B processes ARP request and emits ARP reply.
    let _ = b.poll(t, &mut db, &mut sb);
    assert_eq!(da.rx.borrow().len(), 1, "peer B sent ARP reply");

    // Host A receives ARP reply and immediately emits deferred UDP datagram.
    let _ = a.poll(t, &mut da, &mut sa);
    assert_eq!(
        db.rx.borrow().len(),
        1,
        "host A emitted deferred UDP datagram after ARP reply"
    );

    // Peer B receives the datagram.
    let _ = b.poll(t, &mut db, &mut sb);
    let mut buf = [0u8; 32];
    let (n, meta) = sb
        .get_mut::<udp::Socket<'_>>(hb)
        .recv_slice(&mut buf)
        .unwrap();
    assert_eq!(&buf[..n], b"deferred-udp");
    assert_eq!(meta.endpoint.port, 40000);
}
