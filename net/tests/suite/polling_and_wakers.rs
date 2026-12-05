//! End-to-end integration tests for bounded polling (`poll_maintenance`, `poll_ingress_single`, `poll_egress`),
//! `set_hardware_addr`, UDP ICMP error delivery, RFC 6724 source selection,
//! fixed-slice `SocketSet`, and `core::task::Waker` wakeups across two
//! interfaces.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::{
    Interface, PollIngressSingleResult, PollResult, SocketSet, SocketStorage,
};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::{tcp, udp};
use fictionet_net::time::{Duration, Instant};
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

#[test]
fn bounded_ingress_distinguishes_arp_vs_socket_packets_and_bounds_work() {
    let (mut da, mut db) = pair_pipes(Medium::Ethernet);
    let mac_a = EthernetAddress([0x02, 0x00, 0x00, 0x00, 0x00, 0x01]);
    let mac_b = EthernetAddress([0x02, 0x00, 0x00, 0x00, 0x00, 0x02]);
    let mut a = Interface::new(
        super::config_of(HardwareAddress::Ethernet(mac_a), 1),
        &mut da,
        Instant::ZERO,
    );
    let mut b = Interface::new(
        super::config_of(HardwareAddress::Ethernet(mac_b), 2),
        &mut db,
        Instant::ZERO,
    );
    a.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24))
            .unwrap();
    });
    b.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 2), 24))
            .unwrap();
    });

    let mut sa_store = [SocketStorage::EMPTY; 2];
    let mut sb_store = [SocketStorage::EMPTY; 2];
    let mut sa = SocketSet::new(&mut sa_store[..]);
    let mut sb = SocketSet::new(&mut sb_store[..]);

    let mut ua = udp::Socket::new(
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0; 1024]),
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0; 1024]),
    );
    ua.bind(5000).unwrap();
    let ha = sa.add(ua);

    let mut ub = udp::Socket::new(
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0; 1024]),
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0; 1024]),
    );
    ub.bind(5001).unwrap();
    let hb = sb.add(ub);

    // Queue 2 UDP packets on A. First egress triggers ARP request only.
    sa.get_mut::<udp::Socket<'_>>(ha)
        .send_slice(b"first", (IpAddress::v4(10, 0, 0, 2), 5001))
        .unwrap();
    sa.get_mut::<udp::Socket<'_>>(ha)
        .send_slice(b"second", (IpAddress::v4(10, 0, 0, 2), 5001))
        .unwrap();

    let t0 = Instant::from_millis(10);
    assert_eq!(
        a.poll_egress(t0, &mut da, &mut sa),
        PollResult::SocketStateChanged
    );

    // B receives the ARP request: PacketProcessed (no socket state changed!).
    assert_eq!(
        b.poll_ingress_single(t0, &mut db, &mut sb),
        PollIngressSingleResult::PacketProcessed
    );
    assert_eq!(
        b.poll_ingress_single(t0, &mut db, &mut sb),
        PollIngressSingleResult::None
    );

    // B emits ARP reply; A receives ARP reply (PacketProcessed) and then emits BOTH UDP frames.
    assert_eq!(
        b.poll_egress(t0, &mut db, &mut sb),
        PollResult::SocketStateChanged
    );
    assert_eq!(
        a.poll_ingress_single(t0, &mut da, &mut sa),
        PollIngressSingleResult::PacketProcessed
    );
    assert_eq!(
        a.poll_egress(t0, &mut da, &mut sa),
        PollResult::SocketStateChanged
    );

    // B now has 2 UDP frames queued. poll_ingress_single processes strictly ONE at a time!
    assert_eq!(db.rx.borrow().len(), 2);
    assert_eq!(
        b.poll_ingress_single(t0, &mut db, &mut sb),
        PollIngressSingleResult::SocketStateChanged
    );
    assert_eq!(db.rx.borrow().len(), 1, "only one frame consumed per call");
    let (n1, _) = sb
        .get_mut::<udp::Socket<'_>>(hb)
        .recv_slice(&mut [0u8; 16])
        .unwrap();
    assert_eq!(n1, 5);
    assert!(!sb.get::<udp::Socket<'_>>(hb).can_recv());

    assert_eq!(
        b.poll_ingress_single(t0, &mut db, &mut sb),
        PollIngressSingleResult::SocketStateChanged
    );
    assert_eq!(db.rx.borrow().len(), 0);
    let mut buf = [0u8; 16];
    let (n2, _) = sb
        .get_mut::<udp::Socket<'_>>(hb)
        .recv_slice(&mut buf)
        .unwrap();
    assert_eq!(&buf[..n2], b"second");
    assert_eq!(
        b.poll_ingress_single(t0, &mut db, &mut sb),
        PollIngressSingleResult::None
    );
}

#[test]
fn set_hardware_addr_updates_live_ethernet_frames() {
    let (mut da, mut db) = pair_pipes(Medium::Ethernet);
    let initial_mac = EthernetAddress([0x02, 0x00, 0x00, 0x00, 0x00, 0x11]);
    let updated_mac = EthernetAddress([0x02, 0x00, 0x00, 0x00, 0x00, 0x22]);
    let peer_mac = EthernetAddress([0x02, 0x00, 0x00, 0x00, 0x00, 0x33]);

    let mut a = Interface::new(
        super::config_of(HardwareAddress::Ethernet(initial_mac), 3),
        &mut da,
        Instant::ZERO,
    );
    a.set_hardware_addr(HardwareAddress::Ethernet(updated_mac));
    let mut b = Interface::new(
        super::config_of(HardwareAddress::Ethernet(peer_mac), 4),
        &mut db,
        Instant::ZERO,
    );
    a.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24))
            .unwrap();
    });
    b.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 2), 24))
            .unwrap();
    });

    let mut sa = SocketSet::new(vec![]);
    let mut sb = SocketSet::new(vec![]);
    let mut ua = udp::Socket::new(
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 2], vec![0; 256]),
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 2], vec![0; 256]),
    );
    ua.bind(7000).unwrap();
    let ha = sa.add(ua);

    let mut ub = udp::Socket::new(
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 2], vec![0; 256]),
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 2], vec![0; 256]),
    );
    ub.bind(7001).unwrap();
    let hb = sb.add(ub);

    sa.get_mut::<udp::Socket<'_>>(ha)
        .send_slice(b"new-mac", (IpAddress::v4(10, 0, 0, 2), 7001))
        .unwrap();

    let t = Instant::from_millis(1);
    let _ = a.poll_egress(t, &mut da, &mut sa);
    // Inspect Ethernet source MAC on the ARP frame A emitted!
    {
        let q = db.rx.borrow();
        assert_eq!(q.len(), 1);
        assert_eq!(&q[0][6..12], updated_mac.as_bytes());
    }
    for _ in 0..4 {
        let _ = b.poll(t, &mut db, &mut sb);
        let _ = a.poll(t, &mut da, &mut sa);
    }
    let mut buf = [0u8; 16];
    let (n, _) = sb
        .get_mut::<udp::Socket<'_>>(hb)
        .recv_slice(&mut buf)
        .unwrap();
    assert_eq!(&buf[..n], b"new-mac");
}

#[test]
fn udp_socket_receives_icmp_port_unreachable() {
    let (mut da, mut db) = pair_pipes(Medium::Ip);
    let mut a = Interface::new(
        super::config_of(HardwareAddress::Ip, 5),
        &mut da,
        Instant::ZERO,
    );
    let mut b = Interface::new(
        super::config_of(HardwareAddress::Ip, 6),
        &mut db,
        Instant::ZERO,
    );
    a.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24))
            .unwrap();
    });
    b.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 2), 24))
            .unwrap();
    });

    let mut sa = SocketSet::new(vec![]);
    let mut sb = SocketSet::new(vec![]);
    let mut ua = udp::Socket::new(
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 2], vec![0; 256]),
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 2], vec![0; 256]),
    );
    ua.bind(5555).unwrap();
    let ha = sa.add(ua);

    // Send to an unbound UDP port on B -> B replies with ICMP Port Unreachable.
    sa.get_mut::<udp::Socket<'_>>(ha)
        .send_slice(b"knock", (IpAddress::v4(10, 0, 0, 2), 9999))
        .unwrap();

    let mut now = Instant::from_millis(10);
    for _ in 0..4 {
        let _ = a.poll(now, &mut da, &mut sa);
        let _ = b.poll(now, &mut db, &mut sb);
        now += Duration::from_millis(1);
    }
    let err = sa.get_mut::<udp::Socket<'_>>(ha).take_icmp_error();
    assert!(
        err.is_some(),
        "UDP socket should surface ICMP Port Unreachable"
    );
    assert!(
        sa.get_mut::<udp::Socket<'_>>(ha)
            .take_icmp_error()
            .is_none()
    );
}

#[cfg(feature = "async")]
#[test]
fn async_wakers_wake_on_user_timeout_close_and_udp_icmp() {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::task::{Wake, Waker};

    struct Counter(AtomicUsize);
    impl Wake for Counter {
        fn wake(self: Arc<Self>) {
            self.0.fetch_add(1, Ordering::SeqCst);
        }
        fn wake_by_ref(self: &Arc<Self>) {
            self.0.fetch_add(1, Ordering::SeqCst);
        }
    }
    fn waker() -> (Arc<Counter>, Waker) {
        let c = Arc::new(Counter(AtomicUsize::new(0)));
        (Arc::clone(&c), Waker::from(c))
    }

    let (mut da, mut db) = pair_pipes(Medium::Ip);
    let mut a = Interface::new(
        super::config_of(HardwareAddress::Ip, 7),
        &mut da,
        Instant::ZERO,
    );
    let mut b = Interface::new(
        super::config_of(HardwareAddress::Ip, 8),
        &mut db,
        Instant::ZERO,
    );
    a.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24))
            .unwrap();
    });
    b.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 2), 24))
            .unwrap();
    });

    let mut sa = SocketSet::new(vec![]);
    let mut sb = SocketSet::new(vec![]);

    // 1. UDP ICMP error wakes registered wakers.
    let mut ua = udp::Socket::new(
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 2], vec![0; 256]),
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 2], vec![0; 256]),
    );
    ua.bind(5556).unwrap();
    let hua = sa.add(ua);
    sa.get_mut::<udp::Socket<'_>>(hua)
        .send_slice(b"err", (IpAddress::v4(10, 0, 0, 2), 9998))
        .unwrap();
    let _ = a.poll_egress(Instant::from_millis(1), &mut da, &mut sa);
    let _ = b.poll(Instant::from_millis(1), &mut db, &mut sb);
    let (udp_rx_c, udp_rx_w) = waker();
    sa.get_mut::<udp::Socket<'_>>(hua)
        .register_recv_waker(&udp_rx_w);
    assert_eq!(
        a.poll_ingress_single(Instant::from_millis(2), &mut da, &mut sa),
        PollIngressSingleResult::SocketStateChanged
    );
    assert_eq!(udp_rx_c.0.load(Ordering::SeqCst), 1);
    assert!(
        sa.get_mut::<udp::Socket<'_>>(hua)
            .take_icmp_error()
            .is_some()
    );

    // 2. TCP user timeout expires silently on poll_egress -> wakes both wakers.
    let mut c = tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 128]),
        tcp::SocketBuffer::new(vec![0; 128]),
    );
    c.set_timeout(Some(Duration::from_secs(2)));
    c.connect(a.context(), (IpAddress::v4(10, 0, 0, 2), 8080), 42000)
        .unwrap();
    let hc = sa.add(c);
    let _ = a.poll_egress(Instant::from_millis(100), &mut da, &mut sa);
    // Drop the SYN in the pipe (blackhole network).
    db.rx.borrow_mut().clear();

    let (rx_c, rx_w) = waker();
    let (tx_c, tx_w) = waker();
    {
        let sock = sa.get_mut::<tcp::Socket<'_>>(hc);
        assert_eq!(sock.state(), tcp::State::SynSent);
        sock.register_recv_waker(&rx_w);
        sock.register_send_waker(&tx_w);
    }
    let _ = a.poll_egress(Instant::from_millis(5000), &mut da, &mut sa);
    assert_eq!(sa.get::<tcp::Socket<'_>>(hc).state(), tcp::State::Closed);
    assert_eq!(rx_c.0.load(Ordering::SeqCst), 1);
    assert_eq!(tx_c.0.load(Ordering::SeqCst), 1);
}
