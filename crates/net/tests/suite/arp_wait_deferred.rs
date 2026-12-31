//! Regression tests for `Layer::deferred`: while ARP is unresolved for an
//! on-link peer, TCP and UDP stop asking for immediate polls (`poll_at` returns
//! the lower layer's ARP retry deadline, not `now` forever), and once an ARP
//! reply arrives the deferred segment or datagram goes out promptly.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv4Address};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp;
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::{Duration, Instant};
use fictionet_net::{PollResult, Route};

use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::{Net, OwnedNet};

const TCP: TcpBuffers = super::memory::tcp_of(128);
const UDP: UdpBuffers = super::memory::udp_of(4, fictionet_layer_udp::MIN_RECEIVE_BUFFER);

/// A network at 10.0.0.`last` with hardware address `mac` on `device`, its
/// sources seeded from `seed` and its UDP ports from `[udp; 32]`.
fn host(device: &mut Pipe, mac: EthernetAddress, seed: u64, last: u8, udp: u8) -> OwnedNet {
    let mut net = Net::builder(HardwareAddress::Ethernet(mac), super::secrets_of(seed, udp))
        .neighbors(8)
        .build(device, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, last]), 24).unwrap()])
        .unwrap();
    net
}

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

struct Pipe {
    rx: Shared,
    tx: Shared,
    medium: Medium,
    transmit_blocked: bool,
    frame: Vec<u8>,
}

impl Device for Pipe {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.frame = self.rx.borrow_mut().pop_front()?;
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        if self.transmit_blocked {
            return None;
        }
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
            transmit_blocked: false,
        },
        Pipe {
            frame: Vec::new(),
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
    let mut a = host(&mut da, mac, 1, 1, 1);
    let _hc = a
        .connect(
            Endpoint::from((Address::V4([10, 0, 0, 2]), 80)),
            49152,
            TCP,
            TcpOptions::new(),
        )
        .unwrap();
    let t = Instant::from_millis(5);
    let r0 = a.poll(t, &mut da);
    assert_eq!(r0, PollResult::SocketStateChanged);
    assert_eq!(db.rx.borrow().len(), 1, "first poll sends ARP request");
    let at0 = a.poll_at(t);
    assert!(
        at0.is_some_and(|w| w > t),
        "poll_at must advance to ARP retry deadline, got {at0:?} at {t:?}"
    );
    for _ in 1..6 {
        let r = a.poll(t, &mut da);
        assert_eq!(r, PollResult::None);
        assert_eq!(db.rx.borrow().len(), 1, "no spin frames while ARP pending");
        let at = a.poll_at(t);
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
    let mut a = host(&mut da, mac_a, 2, 1, 1);
    let mut b = host(&mut db, mac_b, 3, 2, 2);
    let _hc = a
        .connect(
            Endpoint::from((Address::V4([10, 0, 0, 2]), 80)),
            49152,
            TCP,
            TcpOptions::new(),
        )
        .unwrap();
    let hs = b.listen(80, 1, TCP, TcpOptions::new()).unwrap();

    let t = Instant::from_millis(5);
    let _ = a.poll(t, &mut da);
    assert!(a.poll_at(t).is_some_and(|w| w > t));

    // Peer B processes ARP request and emits ARP reply.
    let _ = b.poll(t, &mut db);
    assert_eq!(da.rx.borrow().len(), 1, "peer B sent ARP reply");

    // Host A receives ARP reply and immediately emits deferred TCP SYN.
    let _ = a.poll(t, &mut da);
    assert_eq!(
        db.rx.borrow().len(),
        1,
        "host A emitted deferred TCP SYN after ARP reply"
    );

    // Peer B receives SYN and moves to SynReceived.
    let _ = b.poll(t, &mut db);
    assert_eq!(
        b.listener(&hs).status().unwrap().unwrap().state,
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
    let mut a = host(&mut da, mac, 4, 1, 1);
    let hu = a.bind_udp(40000, UDP, UdpOptions::new()).unwrap();
    a.udp_mut(&hu)
        .send_to(b"hello", Endpoint::from((Address::V4([10, 0, 0, 2]), 9000)))
        .unwrap();
    let t = Instant::from_millis(5);
    let r0 = a.poll(t, &mut da);
    assert_eq!(r0, PollResult::SocketStateChanged);
    assert_eq!(db.rx.borrow().len(), 1, "first poll sends ARP request");
    let at0 = a.poll_at(t);
    assert!(
        at0.is_some_and(|w| w > t),
        "poll_at must advance to ARP retry deadline, got {at0:?} at {t:?}"
    );
    for _ in 1..6 {
        let r = a.poll(t, &mut da);
        assert_eq!(r, PollResult::None);
        assert_eq!(db.rx.borrow().len(), 1, "no spin frames while ARP pending");
        let at = a.poll_at(t);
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
    let mut a = host(&mut da, mac_a, 5, 1, 1);
    let mut b = host(&mut db, mac_b, 6, 2, 2);
    let ha = a.bind_udp(40000, UDP, UdpOptions::new()).unwrap();
    a.udp_mut(&ha)
        .send_to(
            b"deferred-udp",
            Endpoint::from((Address::V4([10, 0, 0, 2]), 9000)),
        )
        .unwrap();
    let hb = b.bind_udp(9000, UDP, UdpOptions::new()).unwrap();

    let t = Instant::from_millis(5);
    let _ = a.poll(t, &mut da);
    assert!(a.poll_at(t).is_some_and(|w| w > t));

    // Peer B processes ARP request and emits ARP reply.
    let _ = b.poll(t, &mut db);
    assert_eq!(da.rx.borrow().len(), 1, "peer B sent ARP reply");

    // Host A receives ARP reply and immediately emits deferred UDP datagram.
    let _ = a.poll(t, &mut da);
    assert_eq!(
        db.rx.borrow().len(),
        1,
        "host A emitted deferred UDP datagram after ARP reply"
    );

    // Peer B receives the datagram.
    let _ = b.poll(t, &mut db);
    let mut buf = [0u8; 32];
    let (n, meta) = b.udp_mut(&hb).recv_from(&mut buf).unwrap();
    assert_eq!(&buf[..n], b"deferred-udp");
    assert_eq!(meta.endpoint().port, 40000);
}

/// The data octet of the UDP datagram to 10.0.0.2 in the frame `f`, if it
/// is one.
fn datagram_to_b(f: &[u8]) -> Option<u8> {
    let to_b = f[12..14] == [0x08, 0x00] && f[14 + 9] == 17 && f[30..34] == [10, 0, 0, 2];
    to_b.then(|| f[42])
}

/// A socket's datagram to a neighbour that answers waits for none of the
/// datagrams queued before it to neighbours that do not.
#[test]
fn a_datagram_waits_for_no_other_neighbour() {
    let waited = |silent: u8| {
        let (mut da, mut db) = pair_pipes(Medium::Ethernet);
        let mut a = host_a(&mut da);
        let mut b = host(&mut db, EthernetAddress(MAC_B), 6, 2, 2);
        let h = a.bind_udp(40000, UDP, UdpOptions::new()).unwrap();
        for last in (0..silent).map(|i| 100 + i).chain([2]) {
            let to = Endpoint::new(Address::V4([10, 0, 0, last]), 9000);
            a.udp_mut(&h).send_to(&[last], to).unwrap();
        }
        (0..10_000).find(|ms| {
            let now = Instant::from_millis(5 + ms);
            let _ = a.poll(now, &mut da);
            let sent = db.rx.borrow().iter().any(|f| datagram_to_b(f) == Some(2));
            let _ = b.poll(now, &mut db);
            sent
        })
    };
    assert_eq!([0, 1, 2, 3].map(waited), [Some(1); 4], "ms waited");
}

/// Datagrams to one neighbour leave in the order they were queued, also
/// when one to another neighbour waits between them.
#[test]
fn datagrams_to_one_neighbour_keep_their_order() {
    let (mut da, db) = pair_pipes(Medium::Ethernet);
    let mut a = host_a(&mut da);
    let h = a.bind_udp(40000, UDP, UdpOptions::new()).unwrap();
    for (last, data) in [(2, 1), (100, 2), (2, 3)] {
        let to = Endpoint::new(Address::V4([10, 0, 0, last]), 9000);
        a.udp_mut(&h).send_to(&[data], to).unwrap();
    }
    for ms in 0..600 {
        if ms == 500 {
            da.rx.borrow_mut().push_back(arp_reply_to_a());
        }
        let _ = a.poll(Instant::from_millis(5 + ms), &mut da);
    }
    let sent = db.rx.borrow();
    let sent: Vec<u8> = sent.iter().filter_map(|f| datagram_to_b(f)).collect();
    assert_eq!(sent, [1, 3]);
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

fn host_a(da: &mut Pipe) -> OwnedNet {
    host(da, EthernetAddress(MAC_A), 7, 1, 1)
}

/// While the Port Unreachable owed for a datagram to a closed port waits
/// for ARP to resolve its destination, `poll_at` returns the ARP retry
/// deadline in the future, not `now` on every poll.
#[test]
fn icmp_error_poll_at_while_arp_pending() {
    let (mut da, db) = pair_pipes(Medium::Ethernet);
    let mut a = host_a(&mut da);
    let t = Instant::from_micros(5_237);
    da.rx.borrow_mut().push_back(udp_to_a(40200));
    let _ = a.poll(t, &mut da);
    assert_eq!(db.rx.borrow().len(), 1, "first poll sends ARP request");
    assert_eq!(super::ninth_lookup::asked_for(&db.rx.borrow()[0]), Some(2));
    let at0 = a.poll_at(t);
    assert!(
        at0.is_some_and(|w| w > t),
        "poll_at must advance to the ARP retry deadline, got {at0:?} at {t:?}"
    );
    for _ in 1..6 {
        let _ = a.poll(t, &mut da);
        assert_eq!(db.rx.borrow().len(), 1, "no frames while ARP pending");
        assert_eq!(a.poll_at(t), at0, "poll_at stays at the deadline");
    }
    let t1 = Instant::from_millis(6);
    let _ = a.poll(t1, &mut da);
    assert_eq!(db.rx.borrow().len(), 1, "no frames while ARP pending");
    let at1 = a.poll_at(t1);
    assert!(
        at1.is_some_and(|w| w > t1),
        "poll_at must stay in the future a millisecond later, got {at1:?} at {t1:?}"
    );

    let retry = Instant::from_millis(1005);
    assert_eq!(at0, Some(retry));
    assert_eq!(at1, Some(retry));
    let before = Instant::from_micros(retry.total_micros() - 1);
    let _ = a.poll(before, &mut da);
    assert_eq!(db.rx.borrow().len(), 1, "no request before {retry:?}");
    let _ = a.poll(retry, &mut da);
    assert_eq!(db.rx.borrow().len(), 2, "retry at {retry:?}");
    assert_eq!(super::ninth_lookup::asked_for(&db.rx.borrow()[1]), Some(2));
}

/// Once ARP resolves, the parked Port Unreachable goes out on the next poll.
#[test]
fn arp_reply_unblocks_deferred_icmp_error() {
    let (mut da, db) = pair_pipes(Medium::Ethernet);
    let mut a = host_a(&mut da);
    let t = Instant::from_millis(5);
    da.rx.borrow_mut().push_back(udp_to_a(40200));
    let _ = a.poll(t, &mut da);
    assert_eq!(db.rx.borrow_mut().len(), 1, "ARP request");
    db.rx.borrow_mut().clear();
    da.rx.borrow_mut().push_back(arp_reply_to_a());
    let _ = a.poll(t, &mut da);
    let sent = db.rx.borrow_mut().pop_front().expect("ICMP error sent");
    assert_eq!(&sent[12..14], &[0x08, 0x00], "an IPv4 frame");
    assert_eq!(sent[14 + 9], 1, "ICMP");
    assert_eq!(&sent[34..36], &[3, 3], "Destination Unreachable, port");
    assert!(
        a.poll_at(t).is_none_or(|w| w > t),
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
    let hu = a.bind_udp(40000, UDP, UdpOptions::new()).unwrap();
    let t = Instant::from_millis(5);
    da.rx.borrow_mut().push_back(udp_to_a(40200));
    let _ = a.poll(t, &mut da);
    assert_eq!(db.rx.borrow().len(), 1, "ARP request for 10.0.0.2");
    a.udp_mut(&hu)
        .send_to(b"hello", Endpoint::from((Address::V4([10, 0, 0, 3]), 9000)))
        .unwrap();
    let _ = a.poll(t, &mut da);
    assert_eq!(db.rx.borrow().len(), 2, "ARP request for 10.0.0.3");
    assert_eq!(&db.rx.borrow()[1][38..42], &[10, 0, 0, 3]);
    let at = a.poll_at(t);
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
    let t = Instant::from_millis(5);
    da.rx.borrow_mut().push_back(udp_to_a(40200));
    let _ = a.poll(t, &mut da);
    assert_eq!(db.rx.borrow().len(), 1, "ARP request");
    da.rx.borrow_mut().push_back(echo_to_a());
    let _ = a.poll(t, &mut da);
    assert_eq!(db.rx.borrow().len(), 1, "no frames while ARP pending");
    let at = a.poll_at(t);
    assert!(
        at.is_some_and(|w| w > t),
        "poll_at must be in the future, got {at:?} at {t:?}"
    );
    db.rx.borrow_mut().clear();
    da.rx.borrow_mut().push_back(arp_reply_to_a());
    let _ = a.poll(t, &mut da);
    let sent = db.rx.borrow_mut().pop_front().expect("ICMP error sent");
    assert_eq!(sent[14 + 9], 1, "ICMP");
    assert_eq!(&sent[34..36], &[3, 3], "Destination Unreachable, port");
    assert!(
        a.poll_at(t).is_none_or(|w| w > t),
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
    let mut t = Instant::from_millis(5);
    da.rx.borrow_mut().push_back(udp_to_a(40200));
    let _ = a.poll(t, &mut da);
    let mut polls = 0;
    while let Some(next) = a.poll_at(t) {
        assert!(next > t, "poll_at {next:?} must lie ahead of {t:?}");
        t = next;
        let _ = a.poll(t, &mut da);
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

    da.transmit_blocked = true;
    da.rx.borrow_mut().push_back(udp_to_a(40200));
    let _ = a.poll(Instant::from_millis(5), &mut da);
    assert!(db.rx.borrow().is_empty());

    da.transmit_blocked = false;
    let sent_at = Instant::from_millis(17);
    let _ = a.poll(sent_at, &mut da);
    assert_eq!(db.rx.borrow().len(), 1);
    assert_eq!(&db.rx.borrow()[0][12..14], &[0x08, 0x06]);
    assert_eq!(a.poll_at(sent_at), Some(Instant::from_millis(1017)));
}

/// 10.0.0.255 is a host's address in 10/8 and the directed broadcast of
/// 10.0.0/24. Changing the prefix from 8 to 24 and back does not let a
/// second ARP request for it go within a second of the first (RFC 1122
/// section 2.3.2.1).
#[test]
fn a_prefix_changed_and_changed_back_keeps_the_arp_request_spacing() {
    let (mut da, db) = pair_pipes(Medium::Ethernet);
    let mut a = host_a(&mut da);
    let own = |prefix| [Cidr::new(Address::V4([10, 0, 0, 1]), prefix).unwrap()];
    a.set_ip_addrs(&own(8)).unwrap();
    let hu = a.bind_udp(40000, UDP, UdpOptions::new()).unwrap();
    let to = Endpoint::from((Address::V4([10, 0, 0, 255]), 9000));
    a.udp_mut(&hu).send_to(b"hello", to).unwrap();
    let _ = a.poll(Instant::from_millis(5), &mut da);
    a.set_ip_addrs(&own(24)).unwrap();
    a.set_ip_addrs(&own(8)).unwrap();

    let mut asked = db
        .rx
        .borrow_mut()
        .drain(..)
        .map(|f| (5, f))
        .collect::<Vec<_>>();
    for t in [6, 1004, 1005] {
        let _ = a.poll(Instant::from_millis(t), &mut da);
        asked.extend(db.rx.borrow_mut().drain(..).map(|f| (t, f)));
    }
    assert!(
        asked
            .iter()
            .all(|(_, f)| f[12..14] == [0x08, 0x06] && f[38..42] == [10, 0, 0, 255]),
        "only ARP requests for 10.0.0.255 went"
    );
    let times: Vec<i64> = asked.iter().map(|(t, _)| *t).collect();
    assert_eq!(times, [5, 1005], "when they went, in milliseconds");
}

/// An ARP request names the first address of the list given last as its
/// sender (RFC 826), whatever part of the list the host held before, and
/// routes set after it change nothing there.
#[test]
fn arp_request_names_the_first_address_given() {
    let (mut da, db) = pair_pipes(Medium::Ethernet);
    let mac = EthernetAddress([0x02, 0, 0, 0, 0, 0x0a]);
    let mut net = host(&mut da, mac, 3, 1, 1);
    let socket = net.bind_udp(9000, UDP, UdpOptions::new()).unwrap();
    let lists: [&[u8]; 9] = [
        &[1, 2, 3],
        &[2, 1, 3],
        &[2, 4],
        &[4, 4, 2],
        &[5, 4, 2],
        &[2],
        &[],
        &[6, 2],
        &[2, 6, 7, 8],
    ];
    let mut ms = 0;
    for (peer, list) in (100..).zip(lists) {
        let cidrs: Vec<Cidr> = list
            .iter()
            .map(|last| Cidr::new(Address::V4([10, 0, 0, *last]), 24).unwrap())
            .collect();
        net.set_ip_addrs(&cidrs).unwrap();
        for routes in [false, true] {
            if routes {
                let gateway = Ipv4Address::new(10, 0, 0, 254);
                net.set_routes(&[Route::new_ipv4_gateway(gateway)]).unwrap();
                let _ = net.poll_ingress_single(Instant::from_millis(ms), &mut super::NoFrames);
            }
            let to = Address::V4([10, 0, 0, peer + if routes { 50 } else { 0 }]);
            let _ = net.udp_mut(&socket).send_to(b"x", Endpoint::new(to, 9000));
            net.poll(Instant::from_millis(ms), &mut da);
            let senders: Vec<u8> = db
                .rx
                .borrow_mut()
                .drain(..)
                .filter(|f| {
                    f[12..14] == [8, 6]
                        && f[38..42] == [10, 0, 0, peer + if routes { 50 } else { 0 }]
                })
                .map(|f| f[31])
                .collect();
            let first: Vec<u8> = list.first().copied().into_iter().collect();
            assert_eq!(senders, first, "addresses {list:?}, routes set: {routes}");
            // Past every retry, so that the next lookup finds a free place.
            for _ in 0..10 {
                ms += 1000;
                net.poll(Instant::from_millis(ms), &mut da);
            }
            db.rx.borrow_mut().clear();
        }
    }
}

/// Settings set again as they were keep the time the host asked to be
/// polled at. All the places of the ARP cache went to neighbours asked
/// within the last second, so the request for one more waits until a place
/// frees (RFC 1122 section 2.3.2.1). A program that polls only when
/// `poll_at` says sends it then.
#[test]
fn settings_set_again_keep_the_wake_of_a_lookup() {
    let now = Instant::from_millis(5);
    let settings: [fn(&mut OwnedNet, Instant); 3] = [
        |_, _| {},
        |net, now| {
            net.set_routes(&[]).unwrap();
            let _ = net.poll_ingress_single(now, &mut super::NoFrames);
        },
        |net, _| {
            net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap()])
                .unwrap();
        },
    ];
    for (which, set_again) in settings.into_iter().enumerate() {
        let (mut da, db) = pair_pipes(Medium::Ethernet);
        let mut net = host_a(&mut da);
        let socket = net.bind_udp(9000, UDP, UdpOptions::new()).unwrap();
        let send = |net: &mut OwnedNet, last| {
            let to = Endpoint::new(Address::V4([10, 0, 0, last]), 9000);
            net.udp_mut(&socket).send_to(b"x", to).unwrap();
        };
        for last in 100..108 {
            send(&mut net, last);
            net.poll(now, &mut da);
            let mut reply = arp_reply_to_a();
            reply[31] = last;
            da.rx.borrow_mut().push_back(reply);
            net.poll(now, &mut da);
        }
        db.rx.borrow_mut().clear();
        send(&mut net, 2);
        net.poll(now, &mut da);
        assert!(db.rx.borrow().is_empty(), "no place is free yet");

        set_again(&mut net, now);
        let frees = Instant::from_millis(1005);
        assert_eq!(net.poll_at(now), Some(frees), "settings {which}");
        net.poll(frees, &mut da);
        let request = db.rx.borrow_mut().pop_front().expect("an ARP request");
        assert_eq!((&request[12..14], request[41]), (&[8, 6][..], 2));
    }
}

/// An address or broadcast change wakes the UDP socket immediately. That poll
/// finds the ARP cache still full and restores the wake for the first free place.
#[test]
fn changing_addresses_keeps_the_wake_of_a_lookup() {
    let own = |last, prefix| Cidr::new(Address::V4([10, 0, 0, last]), prefix).unwrap();
    for (before, after) in [
        (vec![own(1, 24)], vec![own(1, 24), own(3, 24)]),
        (vec![own(1, 24), own(3, 24)], vec![own(1, 24)]),
        (vec![own(1, 24), own(3, 24)], vec![own(1, 24), own(3, 25)]),
    ] {
        let (mut device, peer) = pair_pipes(Medium::Ethernet);
        let mut net = host_a(&mut device);
        net.set_ip_addrs(&before).unwrap();
        let socket = net.bind_udp(9000, UDP, UdpOptions::new()).unwrap();
        let send = |net: &mut OwnedNet, last| {
            let to = Endpoint::new(Address::V4([10, 0, 0, last]), 9000);
            net.udp_mut(&socket).send_to(b"x", to).unwrap();
        };
        let asked = Instant::from_millis(5);
        let waiting = Instant::from_millis(7);
        let frees = Instant::from_millis(1005);
        for last in 100..108 {
            send(&mut net, last);
            net.poll(asked, &mut device);
            let request = peer.rx.borrow_mut().pop_front().expect("an ARP request");
            assert_eq!((&request[12..14], request[41]), (&[8, 6][..], last));
            let mut reply = arp_reply_to_a();
            reply[31] = last;
            device.rx.borrow_mut().push_back(reply);
            net.poll(asked, &mut device);
            assert_eq!(peer.rx.borrow_mut().drain(..).count(), 1);
        }

        send(&mut net, 2);
        net.poll(waiting, &mut device);
        assert!(peer.rx.borrow().is_empty());
        assert_eq!(net.poll_at(waiting), Some(frees));

        net.set_ip_addrs(&after).unwrap();
        let wake = net
            .poll_at(waiting)
            .expect("configuration wakes the socket");
        assert_eq!(wake, waiting, "{before:?} -> {after:?}");
        net.poll(wake, &mut device);
        assert!(peer.rx.borrow().is_empty());
        assert_eq!(net.poll_at(wake), Some(frees), "{before:?} -> {after:?}");
        net.poll(frees, &mut device);
        let request = peer.rx.borrow_mut().pop_front().expect("an ARP request");
        assert_eq!((&request[12..14], request[41]), (&[8, 6][..], 2));
    }
}

/// A Redirect sends the path to 172.16.0.1 by 10.0.0.3, whose link address
/// is not known. A SYN on that path waits for it, and a datagram to another
/// host past the router goes in the same poll. The SYN's first hop stays
/// 10.0.0.3, so nothing goes before the time `poll_at` names.
#[test]
fn poll_at_names_the_time_a_syn_waiting_for_a_redirects_router_can_go() {
    let (mut device, peer) = pair_pipes(Medium::Ethernet);
    let mac = [2, 0, 0, 0, 0, 1];
    let router = [2, 0, 0, 0, 0, 2];
    let mut net = host(&mut device, EthernetAddress(mac), 9, 1, 1);
    let by = Ipv4Address::new(10, 0, 0, 2);
    net.learn_neighbor(by, EthernetAddress(router));
    net.set_routes(&[Route::new_ipv4_gateway(by)]).unwrap();
    let far = Address::V4([172, 16, 0, 1]);
    let udp = net.bind_udp(700, UDP, UdpOptions::new()).unwrap();
    net.udp_mut(&udp)
        .send_to(b"first", Endpoint::new(far, 9))
        .unwrap();
    net.poll(Instant::from_millis(1), &mut device);
    let first = peer.rx.borrow_mut().pop_front().expect("goes by 10.0.0.2");

    let mut icmp = vec![5, 1, 0, 0, 10, 0, 0, 3];
    icmp.extend(&first[14..42]);
    let sum = checksum(&icmp).to_be_bytes();
    icmp[2..4].copy_from_slice(&sum);
    let mut ip = vec![
        0x45, 0, 0, 56, 0, 0, 0, 0, 64, 1, 0, 0, 10, 0, 0, 2, 10, 0, 0, 1,
    ];
    let sum = checksum(&ip).to_be_bytes();
    ip[10..12].copy_from_slice(&sum);
    let redirect = [&mac[..], &router[..], &[8, 0], &ip[..], &icmp[..]].concat();
    device.rx.borrow_mut().push_back(redirect);
    net.poll(Instant::from_millis(2), &mut device);

    let _syn = net
        .connect(Endpoint::new(far, 80), 49152, TCP, TcpOptions::new())
        .unwrap();
    let other = Endpoint::new(Address::V4([172, 16, 0, 9]), 9);
    net.udp_mut(&udp).send_to(b"other", other).unwrap();
    net.poll(Instant::from_millis(5), &mut device);
    peer.rx.borrow_mut().clear();

    let named = net.poll_at(Instant::from_millis(5)).expect("the SYN waits");
    assert!(named > Instant::from_millis(6), "{named:?}");
    net.poll(Instant::from_millis(6), &mut device);
    assert!(peer.rx.borrow().is_empty(), "sent before {named:?}");
}

/// 10.0.0.1/16 owes an Echo Reply to 10.0.0.255, which waits for ARP, also
/// where the device takes no frame. New addresses end the wait. With the
/// prefix 24 the address is a broadcast, which needs no ARP: the reply goes
/// at once ("Every host MUST implement an ICMP Echo server function", RFC
/// 1122 section 3.2.2.6). With the same addresses it waits as before and goes
/// once ARP answers, and no ARP request goes twice in a second. Addresses the
/// stack holds already are no change, so with the request sent `poll_at` still
/// names the next one: a poll before it would have nothing to send.
#[test]
fn a_reply_that_waits_is_offered_again_at_new_addresses() {
    let ours = |bits| [Cidr::new(Address::V4([10, 0, 0, 1]), bits).unwrap()];
    let is_arp = |frame: &Vec<u8>| frame[12..14] == [8, 6];
    for blocked in [false, true] {
        for prefix in [16, 24] {
            let (mut device, peer) = pair_pipes(Medium::Ethernet);
            let mut net = host_a(&mut device);
            net.set_ip_addrs(&ours(16)).unwrap();
            let echo = [
                &MAC_A[..],
                &[2, 0, 0, 0, 0, 9, 8, 0],
                &[0x45, 0, 0, 28, 0, 0, 0, 0, 64, 1, 101, 226],
                &[10, 0, 0, 255, 10, 0, 0, 1, 8, 0, 0xf7, 0xff, 0, 0, 0, 0],
            ]
            .concat();
            device.rx.borrow_mut().push_back(echo);
            device.transmit_blocked = blocked;
            let five = Instant::from_millis(5);
            net.poll(five, &mut device);
            assert_eq!(
                peer.rx.borrow().iter().filter(|f| is_arp(f)).count(),
                usize::from(!blocked)
            );
            peer.rx.borrow_mut().clear();
            device.transmit_blocked = false;

            net.set_ip_addrs(&ours(prefix)).unwrap();
            let due = if blocked || prefix == 24 { 5 } else { 1005 };
            assert_eq!(
                net.poll_at(five),
                Some(Instant::from_millis(due)),
                "blocked {blocked}, /{prefix}"
            );
            net.poll(Instant::from_millis(6), &mut device);
            let sent = core::mem::take(&mut *peer.rx.borrow_mut());
            if prefix == 24 {
                assert_eq!(sent.len(), 1, "blocked {blocked}: the reply goes at 6 ms");
                assert_eq!(sent[0][..6], [0xff; 6]);
                assert_eq!(sent[0][30..35], [10, 0, 0, 255, 0], "an Echo Reply");
            } else {
                assert!(sent.iter().all(is_arp));
                assert_eq!(
                    sent.len(),
                    usize::from(blocked),
                    "one ARP request in a second"
                );
                let next = Instant::from_millis(if blocked { 1006 } else { 1005 });
                assert_eq!(net.poll_at(Instant::from_millis(6)), Some(next));

                let mut answer = arp_reply_to_a();
                answer[31] = 255;
                device.rx.borrow_mut().push_back(answer);
                net.poll(Instant::from_millis(7), &mut device);
                let sent = core::mem::take(&mut *peer.rx.borrow_mut());
                assert_eq!(sent.len(), 1, "blocked {blocked}: the reply goes at 7 ms");
                assert_eq!(sent[0][..6], MAC_B);
                assert_eq!(sent[0][30..35], [10, 0, 0, 255, 0], "an Echo Reply");
            }
        }
    }
}

/// A way to `to` by the gateway 10.0.0.`gateway`.
fn by(to: Address, prefix: u8, gateway: u8) -> Route {
    Route {
        cidr: Cidr::new(to, prefix).unwrap(),
        via_router: Address::V4([10, 0, 0, gateway]),
        preferred_until: None,
        expires_at: None,
    }
}

/// The IPv4 packets the host sent.
fn packets(sent: &Shared) -> usize {
    let mut sent = sent.borrow_mut();
    let count = sent.iter().filter(|frame| frame[12..14] == [8, 0]).count();
    sent.clear();
    count
}

/// A SYN and a datagram wait for the link address of their hop, and `change`
/// gives them another, by 10.0.0.3, whose link address is known. They can go
/// now, so `poll_at` says now, and the poll sends them.
fn goes_after(routes: &[Route], remote: Address, change: impl FnOnce(&mut OwnedNet)) {
    let (mut device, peer) = pair_pipes(Medium::Ethernet);
    let mac = EthernetAddress([2, 0, 0, 0, 0, 1]);
    let mut net = host(&mut device, mac, 9, 1, 1);
    let known = Ipv4Address::new(10, 0, 0, 3);
    net.learn_neighbor(known, EthernetAddress([2, 0, 0, 0, 0, 3]));
    net.set_routes(routes).unwrap();
    let _stream = net
        .connect(Endpoint::new(remote, 80), 49152, TCP, TcpOptions::new())
        .unwrap();
    let socket = net.bind_udp(700, UDP, UdpOptions::new()).unwrap();
    net.udp_mut(&socket)
        .send_to(b"waits", Endpoint::new(remote, 9))
        .unwrap();
    let now = Instant::from_millis(5);
    net.poll(now, &mut device);
    assert_eq!(packets(&peer.rx), 0, "both wait");
    assert!(net.poll_at(now).is_some_and(|due| due > now));
    change(&mut net);
    assert_eq!(net.poll_at(now), Some(now));
    assert_eq!(net.poll_delay(now), Some(Duration::ZERO));
    net.poll(now, &mut device);
    assert_eq!(packets(&peer.rx), 2, "both go");
    assert!(net.poll_at(now).is_some_and(|due| due > now));
}

/// With the prefix one bit longer the remote is no longer on the link.
#[test]
fn poll_at_says_now_when_new_addresses_give_a_waiting_send_another_hop() {
    let every = by(Address::V4([0, 0, 0, 0]), 0, 3);
    goes_after(&[every], Address::V4([10, 0, 0, 200]), |net| {
        let address = Cidr::new(Address::V4([10, 0, 0, 1]), 25).unwrap();
        net.set_ip_addrs(&[address]).unwrap();
    });
}

/// New routes are in force once a maintenance has run.
#[test]
fn poll_at_says_now_when_new_routes_give_a_waiting_send_another_hop() {
    let far = Address::V4([172, 16, 0, 0]);
    goes_after(&[by(far, 16, 9)], Address::V4([172, 16, 0, 1]), |net| {
        net.set_routes(&[by(far, 16, 3)]).unwrap();
        let _ = net.poll_ingress_single(Instant::from_millis(5), &mut super::NoFrames);
    });
}

/// Every IPv4 Identification a datagram without DF draws reaches the wire:
/// with an ARP deferral at the start, a full
/// device on some polls, a full socket queue, and the address taken away
/// while datagrams wait (a local network error), the Identifications of one
/// destination on the wire step by exactly one, across a wrap.
#[test]
fn ipv4_identifications_reach_the_wire_without_gaps_across_refusals() {
    let (mut da, mut db) = pair_pipes(Medium::Ethernet);
    let mut a = host_a(&mut da);
    let mut b = host(&mut db, EthernetAddress(MAC_B), 8, 2, 2);
    let hu = a
        .bind_udp(
            40000,
            UDP,
            UdpOptions::new().df_mode(fictionet_net::socket::udp::DfMode::Dont),
        )
        .unwrap();
    let to = Endpoint::from((Address::V4([10, 0, 0, 2]), 9000));
    let address = Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap();
    let mut ids: Vec<u16> = Vec::new();
    let (mut queued, mut full_queue, mut full_device, mut no_address, mut arp) =
        (0u32, 0u32, 0u32, 0u32, 0u32);
    let mut state = 0x2545_f491_4f6c_dd1du64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let now = Instant::ZERO;
    let mut step = 0u32;
    while ids.len() < 70_000 && step < 2_000_000 {
        step += 1;
        let roll = next() % 100;
        if roll < 70 {
            match a.udp_mut(&hu).send_to(b"x", to) {
                Ok(_) => queued += 1,
                Err(_) => full_queue += 1,
            }
        }
        da.transmit_blocked = roll % 7 == 0;
        if da.transmit_blocked {
            full_device += 1;
        }
        if step.is_multiple_of(20_000) {
            // The address goes while datagrams wait, then comes back.
            a.set_ip_addrs(&[]).unwrap();
            let _ = a.poll(now, &mut da);
            a.set_ip_addrs(&[address]).unwrap();
            no_address += 1;
        }
        let _ = a.poll(now, &mut da);
        // Frames A sent: UDP ones are read, ARP ones go on to B, which
        // answers.
        let sent: Vec<Vec<u8>> = db.rx.borrow_mut().drain(..).collect();
        let mut to_b = false;
        for frame in sent {
            match &frame[12..14] {
                [0x08, 0x06] => {
                    db.rx.borrow_mut().push_back(frame);
                    to_b = true;
                    arp += 1;
                }
                [0x08, 0x00] if frame[14 + 9] == 17 => {
                    assert_eq!(frame[14 + 6] & 0x40, 0, "DF clear");
                    ids.push(u16::from_be_bytes([frame[14 + 4], frame[14 + 5]]));
                }
                _ => {}
            }
        }
        if to_b {
            let _ = b.poll(now, &mut db);
            // B's own frames toward A other than ARP are not needed.
            da.rx.borrow_mut().retain(|f| f[12..14] == [0x08, 0x06]);
        }
    }
    let gaps: Vec<(usize, u16, u16)> = ids
        .windows(2)
        .enumerate()
        .filter(|(_, w)| w[1] != w[0].wrapping_add(1))
        .map(|(i, w)| (i, w[0], w[1]))
        .collect();
    let wrapped = ids.windows(2).filter(|w| w[1] < w[0]).count();
    eprintln!(
        "on the wire {}, queued {queued}, full queue {full_queue}, full device {full_device}, \
         address taken {no_address}, ARP frames {arp}, wraps {wrapped}, gaps {}",
        ids.len(),
        gaps.len()
    );
    assert_eq!(ids.len(), 70_000, "datagrams reached the wire");
    assert!(wrapped >= 1, "the counter wrapped");
    assert!(arp >= 1 && full_queue > 0 && full_device > 0 && no_address > 0);
    assert!(
        gaps.is_empty(),
        "draws not sent: {:?}",
        &gaps[..gaps.len().min(10)]
    );
}
