//! End-to-end integration tests for bounded polling (`poll_maintenance`, `poll_ingress_single`, `poll_egress`),
//! `set_hardware_addr`, UDP ICMP error delivery, and a TCP user timeout,
//! across two interfaces.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::{Interface, PollIngressSingleResult, PollResult, SocketConfig};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp;
use fictionet_net::time::{Duration, Instant};
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint};

use super::memory::{Memory, layout, owned, set, sized, tcp_options};

/// The least octets a UDP queue may hold.
const MIN: usize = fictionet_layer_udp::MIN_RECEIVE_BUFFER;

/// One TCP connection of 128-octet buffers and one UDP socket of queues of
/// 2 datagrams and the least octets a UDP queue may hold.
const fn limits(id: u32) -> SocketConfig {
    sized(id, 1, 128, 1, 2, MIN)
}

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

struct Pipe {
    rx: Shared,
    tx: Shared,
    medium: Medium,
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
        self.tx.borrow_mut().push_back(packet);
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: self.medium,
            max_transmission_unit: match self.medium {
                Medium::Ethernet => 1514,
                Medium::Ip => 1500,
            },
            ..DeviceCapabilities::default()
        }
    }
}

fn pair_pipes(medium: Medium) -> (Pipe, Pipe) {
    let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
    let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
    (
        Pipe {
            frame: Vec::new(),
            rx: x.clone(),
            tx: y.clone(),
            medium,
        },
        Pipe {
            frame: Vec::new(),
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
    )
    .unwrap();
    let mut b = Interface::new(
        super::config_of(HardwareAddress::Ethernet(mac_b), 2),
        &mut db,
        Instant::ZERO,
    )
    .unwrap();
    a.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24).unwrap())
            .unwrap();
    })
    .unwrap();
    b.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 2), 24).unwrap())
            .unwrap();
    })
    .unwrap();

    // Sets on fixed arenas of two UDP sockets, each of queues of 4
    // datagrams and the least octets a UDP queue may hold.
    let (ca, cb) = (sized(1, 0, 128, 2, 4, MIN), sized(2, 0, 128, 2, 4, MIN));
    let (mut ma, mut mb) = (Memory::new(&layout(&ca)), Memory::new(&layout(&cb)));
    let mut sa = set(&ca, &mut ma, &a);
    let mut sb = set(&cb, &mut mb, &b);

    let ha = sa.add_udp().unwrap();
    sa.udp_mut().bind(ha, 5000.into()).unwrap();

    let hb = sb.add_udp().unwrap();
    sb.udp_mut().bind(hb, 5001.into()).unwrap();

    // Queue 2 UDP packets on A. First egress triggers ARP request only.
    sa.udp_mut()
        .send_slice(
            ha,
            b"first",
            &IpEndpoint::from((IpAddress::v4(10, 0, 0, 2), 5001)).into(),
        )
        .unwrap();
    sa.udp_mut()
        .send_slice(
            ha,
            b"second",
            &IpEndpoint::from((IpAddress::v4(10, 0, 0, 2), 5001)).into(),
        )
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
    let (n1, _) = sb.udp_mut().recv_slice(hb, &mut [0u8; 16]).unwrap();
    assert_eq!(n1, 5);
    assert!(!sb.udp().status(hb).unwrap().can_recv);

    assert_eq!(
        b.poll_ingress_single(t0, &mut db, &mut sb),
        PollIngressSingleResult::SocketStateChanged
    );
    assert_eq!(db.rx.borrow().len(), 0);
    let mut buf = [0u8; 16];
    let (n2, _) = sb.udp_mut().recv_slice(hb, &mut buf).unwrap();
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
    )
    .unwrap();
    a.set_hardware_addr(HardwareAddress::Ethernet(updated_mac))
        .unwrap();
    let mut b = Interface::new(
        super::config_of(HardwareAddress::Ethernet(peer_mac), 4),
        &mut db,
        Instant::ZERO,
    )
    .unwrap();
    a.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24).unwrap())
            .unwrap();
    })
    .unwrap();
    b.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 2), 24).unwrap())
            .unwrap();
    })
    .unwrap();

    let mut sa = owned(&limits(3), &a);
    let mut sb = owned(&limits(4), &b);
    let ha = sa.add_udp().unwrap();
    sa.udp_mut().bind(ha, 7000.into()).unwrap();

    let hb = sb.add_udp().unwrap();
    sb.udp_mut().bind(hb, 7001.into()).unwrap();

    sa.udp_mut()
        .send_slice(
            ha,
            b"new-mac",
            &IpEndpoint::from((IpAddress::v4(10, 0, 0, 2), 7001)).into(),
        )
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
    let (n, _) = sb.udp_mut().recv_slice(hb, &mut buf).unwrap();
    assert_eq!(&buf[..n], b"new-mac");
}

#[test]
fn udp_socket_receives_icmp_port_unreachable() {
    let (mut da, mut db) = pair_pipes(Medium::Ip);
    let mut a = Interface::new(
        super::config_of(HardwareAddress::Ip, 5),
        &mut da,
        Instant::ZERO,
    )
    .unwrap();
    let mut b = Interface::new(
        super::config_of(HardwareAddress::Ip, 6),
        &mut db,
        Instant::ZERO,
    )
    .unwrap();
    a.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24).unwrap())
            .unwrap();
    })
    .unwrap();
    b.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 2), 24).unwrap())
            .unwrap();
    })
    .unwrap();

    let mut sa = owned(&limits(5), &a);
    let mut sb = owned(&limits(6), &b);
    let ha = sa.add_udp().unwrap();
    sa.udp_mut().bind(ha, 5555.into()).unwrap();

    // Send to an unbound UDP port on B -> B replies with ICMP Port Unreachable.
    sa.udp_mut()
        .send_slice(
            ha,
            b"knock",
            &IpEndpoint::from((IpAddress::v4(10, 0, 0, 2), 9999)).into(),
        )
        .unwrap();

    let mut now = Instant::from_millis(10);
    for _ in 0..4 {
        let _ = a.poll(now, &mut da, &mut sa);
        let _ = b.poll(now, &mut db, &mut sb);
        now += Duration::from_millis(1);
    }
    let err = sa.udp_mut().take_icmp_error(ha).unwrap();
    assert!(
        err.is_some(),
        "UDP socket should surface ICMP Port Unreachable"
    );
    assert!(sa.udp_mut().take_icmp_error(ha).unwrap().is_none());
}

/// A UDP socket's ICMP error is a socket change `poll_ingress_single`
/// reports, and a TCP user timeout that expires closes the connection in
/// `poll_egress`.
#[test]
fn bounded_polls_report_udp_icmp_errors_and_close_on_user_timeout() {
    let (mut da, mut db) = pair_pipes(Medium::Ip);
    let mut a = Interface::new(
        super::config_of(HardwareAddress::Ip, 7),
        &mut da,
        Instant::ZERO,
    )
    .unwrap();
    let mut b = Interface::new(
        super::config_of(HardwareAddress::Ip, 8),
        &mut db,
        Instant::ZERO,
    )
    .unwrap();
    a.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24).unwrap())
            .unwrap();
    })
    .unwrap();
    b.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 2), 24).unwrap())
            .unwrap();
    })
    .unwrap();

    let mut sa = owned(&limits(7), &a);
    let mut sb = owned(&limits(8), &b);

    // 1. A UDP ICMP error.
    let hua = sa.add_udp().unwrap();
    sa.udp_mut().bind(hua, 5556.into()).unwrap();
    sa.udp_mut()
        .send_slice(
            hua,
            b"err",
            &IpEndpoint::from((IpAddress::v4(10, 0, 0, 2), 9998)).into(),
        )
        .unwrap();
    let _ = a.poll_egress(Instant::from_millis(1), &mut da, &mut sa);
    let _ = b.poll(Instant::from_millis(1), &mut db, &mut sb);
    assert_eq!(
        a.poll_ingress_single(Instant::from_millis(2), &mut da, &mut sa),
        PollIngressSingleResult::SocketStateChanged
    );
    assert!(sa.udp_mut().take_icmp_error(hua).unwrap().is_some());

    // 2. The TCP user timeout expires silently on poll_egress.
    let hc = sa.add_tcp().unwrap();
    tcp_options(sa.tcp_mut(), hc, |o| {
        o.timeout = Some(Duration::from_secs(2))
    });
    sa.tcp_mut()
        .connect(
            hc,
            a.context(),
            IpEndpoint::from((IpAddress::v4(10, 0, 0, 2), 8080)).into(),
            42000.into(),
        )
        .unwrap();
    let _ = a.poll_egress(Instant::from_millis(100), &mut da, &mut sa);
    // Drop the SYN in the pipe (blackhole network).
    db.rx.borrow_mut().clear();
    assert_eq!(sa.tcp().status(hc).unwrap().state, tcp::State::SynSent);
    let _ = a.poll_egress(Instant::from_millis(5000), &mut da, &mut sa);
    assert_eq!(sa.tcp().status(hc).unwrap().state, tcp::State::Closed);
}
