//! Regression tests for `Layer::deferred`: while ARP is unresolved for an
//! on-link peer, TCP and UDP stop asking for immediate polls (`poll_at` returns
//! the lower layer's ARP retry deadline, not `now` forever), and once an ARP
//! reply arrives the deferred segment or datagram goes out promptly.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::{Interface, PollResult, SocketSet};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::{tcp, udp};
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr};

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

struct Pipe {
    rx: Shared,
    tx: Shared,
    medium: Medium,
    transmit_blocked: bool,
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
        if self.transmit_blocked {
            return None;
        }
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
            transmit_blocked: false,
        },
        Pipe {
            rx: y,
            tx: x,
            medium,
            transmit_blocked: false,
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
        super::config_of(HardwareAddress::Ethernet(mac), 1),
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
        super::config_of(HardwareAddress::Ethernet(mac_a), 2),
        &mut da,
        Instant::ZERO,
    );
    a.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24))
            .unwrap();
    });
    let mut b = Interface::new(
        super::config_of(HardwareAddress::Ethernet(mac_b), 3),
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
        super::config_of(HardwareAddress::Ethernet(mac), 4),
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
        super::config_of(HardwareAddress::Ethernet(mac_a), 5),
        &mut da,
        Instant::ZERO,
    );
    a.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24))
            .unwrap();
    });
    let mut b = Interface::new(
        super::config_of(HardwareAddress::Ethernet(mac_b), 6),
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

const MAC_A: [u8; 6] = [0x02, 0, 0, 0, 0, 0x0a];
const MAC_B: [u8; 6] = [0x02, 0, 0, 0, 0, 0x0b];

/// An Ethernet frame from `MAC_B` to `MAC_A`: an IPv4 datagram from
/// 10.0.0.2 to 10.0.0.1 carrying a UDP datagram from port 9 to `port`
/// with four octets of data and no checksum.
fn udp_to_a(port: u16) -> Vec<u8> {
    let mut f = Vec::new();
    f.extend_from_slice(&MAC_A);
    f.extend_from_slice(&MAC_B);
    f.extend_from_slice(&[0x08, 0x00]);
    let mut ip = [
        0x45, 0, 0, 32, 0, 0, 0x40, 0, 64, 17, 0, 0, 10, 0, 0, 2, 10, 0, 0, 1,
    ];
    let mut sum = 0u32;
    for pair in ip.chunks(2) {
        sum += u32::from(u16::from_be_bytes([pair[0], pair[1]]));
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    ip[10..12].copy_from_slice(&(!(sum as u16)).to_be_bytes());
    f.extend_from_slice(&ip);
    f.extend_from_slice(&9u16.to_be_bytes());
    f.extend_from_slice(&port.to_be_bytes());
    f.extend_from_slice(&[0, 12, 0, 0, 1, 2, 3, 4]);
    f
}

/// The ARP reply from 10.0.0.2 at `MAC_B` to 10.0.0.1 at `MAC_A`.
fn arp_reply_to_a() -> Vec<u8> {
    let mut f = Vec::new();
    f.extend_from_slice(&MAC_A);
    f.extend_from_slice(&MAC_B);
    f.extend_from_slice(&[0x08, 0x06, 0, 1, 0x08, 0x00, 6, 4, 0, 2]);
    f.extend_from_slice(&MAC_B);
    f.extend_from_slice(&[10, 0, 0, 2]);
    f.extend_from_slice(&MAC_A);
    f.extend_from_slice(&[10, 0, 0, 1]);
    f.resize(60, 0);
    f
}

fn host_a(da: &mut Pipe) -> Interface {
    let mut a = Interface::new(
        super::config_of(HardwareAddress::Ethernet(EthernetAddress(MAC_A)), 7),
        da,
        Instant::ZERO,
    );
    a.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24))
            .unwrap();
    });
    a
}

/// While the Port Unreachable owed for a datagram to a closed port waits
/// for ARP to resolve its destination, `poll_at` returns the ARP retry
/// deadline in the future, not `now` on every poll.
#[test]
fn icmp_error_poll_at_while_arp_pending() {
    let (mut da, db) = pair_pipes(Medium::Ethernet);
    let mut a = host_a(&mut da);
    let mut sa = SocketSet::new(vec![]);
    let t = Instant::from_millis(5);
    da.rx.borrow_mut().push_back(udp_to_a(40200));
    let _ = a.poll(t, &mut da, &mut sa);
    assert_eq!(db.rx.borrow().len(), 1, "first poll sends ARP request");
    let at0 = a.poll_at(t, &sa);
    assert!(
        at0.is_some_and(|w| w > t),
        "poll_at must advance to the ARP retry deadline, got {at0:?} at {t:?}"
    );
    for _ in 1..6 {
        let _ = a.poll(t, &mut da, &mut sa);
        assert_eq!(db.rx.borrow().len(), 1, "no frames while ARP pending");
        assert_eq!(a.poll_at(t, &sa), at0, "poll_at stays at the deadline");
    }
    let t1 = Instant::from_millis(6);
    let _ = a.poll(t1, &mut da, &mut sa);
    assert_eq!(db.rx.borrow().len(), 1, "no frames while ARP pending");
    let at1 = a.poll_at(t1, &sa);
    assert!(
        at1.is_some_and(|w| w > t1),
        "poll_at must stay in the future a millisecond later, got {at1:?} at {t1:?}"
    );
}

#[test]
fn ipv4_identification_deadline_precedes_pending_icmp_resolution() {
    let (mut da, db) = pair_pipes(Medium::Ethernet);
    let mut a = host_a(&mut da);
    let mut sa = SocketSet::new(vec![]);
    let mut u = udp::Socket::new(
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0; 256]),
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0; 256]),
    );
    u.bind(40000).unwrap();
    u.set_df_mode(udp::DfMode::Dont);
    let hu = sa.add(u);

    for group in 1..=64 {
        sa.get_mut::<udp::Socket<'_>>(hu)
            .send_slice(b"a", (IpAddress::v4(239, 0, 0, group), 9000))
            .unwrap();
        let _ = a.poll(Instant::ZERO, &mut da, &mut sa);
        let frame = db.rx.borrow_mut().pop_front().expect("multicast UDP");
        assert_eq!(&frame[18..22], &[0, 1, 0, 0]);
    }

    sa.get_mut::<udp::Socket<'_>>(hu)
        .send_slice(b"b", (IpAddress::v4(239, 0, 0, 65), 9000))
        .unwrap();
    let _ = a.poll(Instant::ZERO, &mut da, &mut sa);
    assert!(db.rx.borrow().is_empty());
    let expires = Instant::from_millis(120_000);
    assert_eq!(a.poll_at(Instant::ZERO, &sa), Some(expires));

    let arp_at = Instant::from_millis(119_999);
    da.rx.borrow_mut().push_back(udp_to_a(40200));
    let _ = a.poll(arp_at, &mut da, &mut sa);
    let arp = db
        .rx
        .borrow_mut()
        .pop_front()
        .expect("ARP request for ICMP");
    assert_eq!(&arp[12..14], &[0x08, 0x06]);
    assert!(db.rx.borrow().is_empty());
    assert_eq!(a.poll_at(arp_at, &sa), Some(expires));

    let _ = a.poll_egress(expires, &mut da, &mut sa);
    let frame = db.rx.borrow_mut().pop_front().expect("multicast UDP");
    assert_eq!(&frame[18..22], &[0, 1, 0, 0]);
    assert_eq!(&frame[30..34], &[239, 0, 0, 65]);
    assert!(a.poll_at(expires, &sa).is_some_and(|at| at > expires));
}

/// Once ARP resolves, the parked Port Unreachable goes out on the next poll.
#[test]
fn arp_reply_unblocks_deferred_icmp_error() {
    let (mut da, db) = pair_pipes(Medium::Ethernet);
    let mut a = host_a(&mut da);
    let mut sa = SocketSet::new(vec![]);
    let t = Instant::from_millis(5);
    da.rx.borrow_mut().push_back(udp_to_a(40200));
    let _ = a.poll(t, &mut da, &mut sa);
    assert_eq!(db.rx.borrow_mut().len(), 1, "ARP request");
    db.rx.borrow_mut().clear();
    da.rx.borrow_mut().push_back(arp_reply_to_a());
    let _ = a.poll(t, &mut da, &mut sa);
    let sent = db.rx.borrow_mut().pop_front().expect("ICMP error sent");
    assert_eq!(&sent[12..14], &[0x08, 0x00], "an IPv4 frame");
    assert_eq!(sent[14 + 9], 1, "ICMP");
    assert_eq!(&sent[34..36], &[3, 3], "Destination Unreachable, port");
    assert!(
        a.poll_at(t, &sa).is_none_or(|w| w > t),
        "nothing left to do at once"
    );
}

/// An Ethernet frame from `MAC_B` to `MAC_A`: an ICMP Echo Request from
/// 10.0.0.2 to 10.0.0.1 with identifier 7 and sequence 1.
fn echo_to_a() -> Vec<u8> {
    let mut f = Vec::new();
    f.extend_from_slice(&MAC_A);
    f.extend_from_slice(&MAC_B);
    f.extend_from_slice(&[0x08, 0x00]);
    let mut ip = [
        0x45, 0, 0, 28, 0, 0, 0x40, 0, 64, 1, 0, 0, 10, 0, 0, 2, 10, 0, 0, 1,
    ];
    let sum = checksum(&ip);
    ip[10..12].copy_from_slice(&sum.to_be_bytes());
    f.extend_from_slice(&ip);
    let mut icmp = [8, 0, 0, 0, 0, 7, 0, 1];
    let sum = checksum(&icmp);
    icmp[2..4].copy_from_slice(&sum.to_be_bytes());
    f.extend_from_slice(&icmp);
    f.resize(60, 0);
    f
}

/// The Internet checksum of `octets`.
fn checksum(octets: &[u8]) -> u16 {
    let mut sum = 0u32;
    for pair in octets.chunks(2) {
        sum += u32::from(u16::from_be_bytes([pair[0], pair[1]]));
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

/// An ICMP error waiting for ARP does not hold back the transports: a UDP
/// datagram queued for another unresolved neighbour still asks ARP for it,
/// and `poll_at` stays in the future.
#[test]
fn icmp_error_waiting_for_arp_lets_udp_send() {
    let (mut da, db) = pair_pipes(Medium::Ethernet);
    let mut a = host_a(&mut da);
    let mut sa = SocketSet::new(vec![]);
    let mut u = udp::Socket::new(
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0; 256]),
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0; 256]),
    );
    u.bind(40000).unwrap();
    let hu = sa.add(u);
    let t = Instant::from_millis(5);
    da.rx.borrow_mut().push_back(udp_to_a(40200));
    let _ = a.poll(t, &mut da, &mut sa);
    assert_eq!(db.rx.borrow().len(), 1, "ARP request for 10.0.0.2");
    sa.get_mut::<udp::Socket<'_>>(hu)
        .send_slice(b"hello", (IpAddress::v4(10, 0, 0, 3), 9000))
        .unwrap();
    let _ = a.poll(t, &mut da, &mut sa);
    assert_eq!(db.rx.borrow().len(), 2, "ARP request for 10.0.0.3");
    assert_eq!(&db.rx.borrow()[1][38..42], &[10, 0, 0, 3]);
    let at = a.poll_at(t, &sa);
    assert!(
        at.is_some_and(|w| w > t),
        "poll_at must be in the future, got {at:?} at {t:?}"
    );
}

/// An Echo Request arriving at the same instant while an ICMP error waits
/// for ARP leaves `poll_at` in the future, and the ARP reply still lets the
/// error out first.
#[test]
fn echo_request_while_icmp_error_waits_for_arp() {
    let (mut da, db) = pair_pipes(Medium::Ethernet);
    let mut a = host_a(&mut da);
    let mut sa = SocketSet::new(vec![]);
    let t = Instant::from_millis(5);
    da.rx.borrow_mut().push_back(udp_to_a(40200));
    let _ = a.poll(t, &mut da, &mut sa);
    assert_eq!(db.rx.borrow().len(), 1, "ARP request");
    da.rx.borrow_mut().push_back(echo_to_a());
    let _ = a.poll(t, &mut da, &mut sa);
    assert_eq!(db.rx.borrow().len(), 1, "no frames while ARP pending");
    let at = a.poll_at(t, &sa);
    assert!(
        at.is_some_and(|w| w > t),
        "poll_at must be in the future, got {at:?} at {t:?}"
    );
    db.rx.borrow_mut().clear();
    da.rx.borrow_mut().push_back(arp_reply_to_a());
    let _ = a.poll(t, &mut da, &mut sa);
    let sent = db.rx.borrow_mut().pop_front().expect("ICMP error sent");
    assert_eq!(sent[14 + 9], 1, "ICMP");
    assert_eq!(&sent[34..36], &[3, 3], "Destination Unreachable, port");
    assert!(
        a.poll_at(t, &sa).is_none_or(|w| w > t),
        "nothing left to do at once"
    );
}

/// With no ARP reply, the waiting ICMP error follows the link's retries:
/// every `poll_at` lies ahead of the poll before it, ARP asks again at each
/// retry, and once resolution fails nothing is left to poll for.
#[test]
fn icmp_error_follows_arp_retries_until_failure() {
    let (mut da, db) = pair_pipes(Medium::Ethernet);
    let mut a = host_a(&mut da);
    let mut sa = SocketSet::new(vec![]);
    let mut t = Instant::from_millis(5);
    da.rx.borrow_mut().push_back(udp_to_a(40200));
    let _ = a.poll(t, &mut da, &mut sa);
    let mut polls = 0;
    while let Some(next) = a.poll_at(t, &sa) {
        assert!(next > t, "poll_at {next:?} must lie ahead of {t:?}");
        t = next;
        let _ = a.poll(t, &mut da, &mut sa);
        polls += 1;
        assert!(polls < 20, "the wait must end");
    }
    let frames = db.rx.borrow();
    assert!(frames.len() > 1, "ARP asked again");
    assert!(
        frames.iter().all(|f| f[12..14] == [0x08, 0x06]),
        "only ARP requests went"
    );
}

/// The retry interval starts when the first ARP request reaches the device.
#[test]
fn icmp_error_retries_from_the_first_transmitted_arp_request() {
    let (mut da, db) = pair_pipes(Medium::Ethernet);
    let mut a = host_a(&mut da);
    let mut sa = SocketSet::new(vec![]);

    da.transmit_blocked = true;
    da.rx.borrow_mut().push_back(udp_to_a(40200));
    let _ = a.poll(Instant::from_millis(5), &mut da, &mut sa);
    assert!(db.rx.borrow().is_empty());

    da.transmit_blocked = false;
    let sent_at = Instant::from_millis(17);
    let _ = a.poll(sent_at, &mut da, &mut sa);
    assert_eq!(db.rx.borrow().len(), 1);
    assert_eq!(&db.rx.borrow()[0][12..14], &[0x08, 0x06]);
    assert_eq!(a.poll_at(sent_at, &sa), Some(Instant::from_millis(1017)));
}
