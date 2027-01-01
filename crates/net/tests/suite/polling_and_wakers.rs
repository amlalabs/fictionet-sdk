//! End-to-end integration tests for bounded polling (`poll_ingress_single`, `poll_egress`),
//! `set_hardware_addr`, UDP ICMP error delivery, a TCP user timeout, and the
//! time a TCP socket call runs at, across two interfaces.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_net::memory::{IpMemory, LinkMemory};
use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use core::time::Duration;
use fictionet_core::{Address, Cidr, Endpoint, Time};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::{PollIngressSingleResult, PollResult};

use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::{Limits, Net, OwnedNet, TcpStream};
use fictionet_stack::sockets::{TcpMemory, UdpMemory};

use super::memory::octets_for;

const TCP: TcpBuffers = super::memory::tcp_of(128);
/// Queues of 4 datagrams and the least octets a UDP queue may hold.
const UDP: UdpBuffers = super::memory::udp_of(4, MIN);

/// The least octets a UDP queue may hold.
const MIN: usize = fictionet_layer_udp::MIN_RECEIVE_BUFFER;

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

struct Pipe {
    rx: Shared,
    tx: Shared,
    medium: Medium,
    /// The device takes no frame to send.
    full: bool,
    frame: Vec<u8>,
}

impl Device for Pipe {
    fn receive(&mut self, _: Time) -> Option<&[u8]> {
        self.frame = self.rx.borrow_mut().pop_front()?;
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Time, len: usize) -> Option<&mut [u8]> {
        if self.full {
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
            full: false,
        },
        Pipe {
            frame: Vec::new(),
            rx: y,
            tx: x,
            medium,
            full: false,
        },
    )
}

/// A network on `device` with `hardware`, seeded `seed`, its UDP ports
/// drawn from `[seed; 32]`.
fn network(device: &mut Pipe, hardware: HardwareAddress, seed: u8) -> OwnedNet {
    Net::builder(hardware, super::secrets_of(u64::from(seed), seed))
        .build(device, Time::ZERO)
        .unwrap()
}

/// Gives `net` the address 10.0.0.`last`/24.
fn address<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    net: &mut Net<TM, UM, LM, IM>,
    last: u8,
) {
    net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, last]), 24).unwrap()])
        .unwrap();
}

fn egress<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    net: &mut Net<TM, UM, LM, IM>,
    now: Time,
    device: &mut Pipe,
) -> PollResult {
    net.poll_egress(now, device)
}

fn ingress<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    net: &mut Net<TM, UM, LM, IM>,
    now: Time,
    device: &mut Pipe,
) -> PollIngressSingleResult {
    net.poll_ingress_single(now, device)
}

#[test]
fn bounded_ingress_distinguishes_arp_vs_socket_packets_and_bounds_work() {
    let (mut da, mut db) = pair_pipes(Medium::Ethernet);
    let mac_a = EthernetAddress([0x02, 0x00, 0x00, 0x00, 0x00, 0x01]);
    let mac_b = EthernetAddress([0x02, 0x00, 0x00, 0x00, 0x00, 0x02]);

    // Networks on fixed arenas of two UDP sockets.
    let limits = Limits::new().udp(&[(2, UDP)]);
    let mut ma = octets_for(&limits);
    let mut mb = octets_for(&limits);
    let mut a = Net::builder_in(
        HardwareAddress::Ethernet(mac_a),
        super::secrets_of(1, 1),
        limits,
    )
    .build_in(&mut ma, &mut da, Time::ZERO)
    .unwrap();
    let mut b = Net::builder_in(
        HardwareAddress::Ethernet(mac_b),
        super::secrets_of(2, 2),
        limits,
    )
    .build_in(&mut mb, &mut db, Time::ZERO)
    .unwrap();
    address(&mut a, 1);
    address(&mut b, 2);

    let ha = a.bind_udp(5000, UDP, UdpOptions::new()).unwrap();
    let hb = b.bind_udp(5001, UDP, UdpOptions::new()).unwrap();

    // Queue 2 UDP packets on A. First egress triggers ARP request only.
    a.udp_mut(&ha)
        .send_to(b"first", (Address::V4([10, 0, 0, 2]), 5001))
        .unwrap();
    a.udp_mut(&ha)
        .send_to(b"second", (Address::V4([10, 0, 0, 2]), 5001))
        .unwrap();

    let t0 = Time::from_millis(10);
    assert_eq!(egress(&mut a, t0, &mut da), PollResult::SocketStateChanged);

    // B receives the ARP request: PacketProcessed (no socket state changed!).
    assert_eq!(
        ingress(&mut b, t0, &mut db),
        PollIngressSingleResult::PacketProcessed
    );
    assert_eq!(ingress(&mut b, t0, &mut db), PollIngressSingleResult::None);

    // B emits ARP reply; A receives ARP reply (PacketProcessed) and then emits BOTH UDP frames.
    assert_eq!(egress(&mut b, t0, &mut db), PollResult::SocketStateChanged);
    assert_eq!(
        ingress(&mut a, t0, &mut da),
        PollIngressSingleResult::PacketProcessed
    );
    assert_eq!(egress(&mut a, t0, &mut da), PollResult::SocketStateChanged);

    // B now has 2 UDP frames queued. poll_ingress_single processes strictly ONE at a time!
    assert_eq!(db.rx.borrow().len(), 2);
    assert_eq!(
        ingress(&mut b, t0, &mut db),
        PollIngressSingleResult::SocketStateChanged
    );
    assert_eq!(db.rx.borrow().len(), 1, "only one frame consumed per call");
    let (n1, _) = b.udp_mut(&hb).recv_from(&mut [0u8; 16]).unwrap();
    assert_eq!(n1, 5);
    assert!(!b.udp(&hb).status().unwrap().can_recv);

    assert_eq!(
        ingress(&mut b, t0, &mut db),
        PollIngressSingleResult::SocketStateChanged
    );
    assert_eq!(db.rx.borrow().len(), 0);
    let mut buf = [0u8; 16];
    let (n2, _) = b.udp_mut(&hb).recv_from(&mut buf).unwrap();
    assert_eq!(&buf[..n2], b"second");
    assert_eq!(ingress(&mut b, t0, &mut db), PollIngressSingleResult::None);
}

#[test]
fn set_hardware_addr_updates_live_ethernet_frames() {
    let (mut da, mut db) = pair_pipes(Medium::Ethernet);
    let initial_mac = EthernetAddress([0x02, 0x00, 0x00, 0x00, 0x00, 0x11]);
    let updated_mac = EthernetAddress([0x02, 0x00, 0x00, 0x00, 0x00, 0x22]);
    let peer_mac = EthernetAddress([0x02, 0x00, 0x00, 0x00, 0x00, 0x33]);

    let mut a = network(&mut da, HardwareAddress::Ethernet(initial_mac), 3);
    a.set_hardware_addr(HardwareAddress::Ethernet(updated_mac))
        .unwrap();
    let mut b = network(&mut db, HardwareAddress::Ethernet(peer_mac), 4);
    address(&mut a, 1);
    address(&mut b, 2);

    let ha = a.bind_udp(7000, UDP, UdpOptions::new()).unwrap();
    let hb = b.bind_udp(7001, UDP, UdpOptions::new()).unwrap();

    a.udp_mut(&ha)
        .send_to(b"new-mac", (Address::V4([10, 0, 0, 2]), 7001))
        .unwrap();

    let t = Time::from_millis(1);
    let _ = egress(&mut a, t, &mut da);
    // Inspect Ethernet source MAC on the ARP frame A emitted!
    {
        let q = db.rx.borrow();
        assert_eq!(q.len(), 1);
        assert_eq!(&q[0][6..12], updated_mac.as_bytes());
    }
    for _ in 0..4 {
        let _ = b.poll(t, &mut db);
        let _ = a.poll(t, &mut da);
    }
    let mut buf = [0u8; 16];
    let (n, _) = b.udp_mut(&hb).recv_from(&mut buf).unwrap();
    assert_eq!(&buf[..n], b"new-mac");
}

#[test]
fn udp_socket_receives_icmp_port_unreachable() {
    let (mut da, mut db) = pair_pipes(Medium::Ip);
    let mut a = network(&mut da, HardwareAddress::Ip, 5);
    let mut b = network(&mut db, HardwareAddress::Ip, 6);
    address(&mut a, 1);
    address(&mut b, 2);

    let ha = a.bind_udp(5555, UDP, UdpOptions::new()).unwrap();

    // Send to an unbound UDP port on B -> B replies with ICMP Port Unreachable.
    a.udp_mut(&ha)
        .send_to(b"knock", (Address::V4([10, 0, 0, 2]), 9999))
        .unwrap();

    let mut now = Time::from_millis(10);
    for _ in 0..4 {
        let _ = a.poll(now, &mut da);
        let _ = b.poll(now, &mut db);
        now = now + Duration::from_millis(1);
    }
    let err = a.udp_mut(&ha).take_error().unwrap();
    assert!(
        err.is_some(),
        "UDP socket should surface ICMP Port Unreachable"
    );
    assert!(a.udp_mut(&ha).take_error().unwrap().is_none());
}

/// A UDP socket's ICMP error is a socket change `poll_ingress_single`
/// reports, and a TCP user timeout that expires closes the connection in
/// `poll_egress`.
#[test]
fn bounded_polls_report_udp_icmp_errors_and_close_on_user_timeout() {
    let (mut da, mut db) = pair_pipes(Medium::Ip);
    let mut a = network(&mut da, HardwareAddress::Ip, 7);
    let mut b = network(&mut db, HardwareAddress::Ip, 8);
    address(&mut a, 1);
    address(&mut b, 2);

    // 1. A UDP ICMP error.
    let hua = a.bind_udp(5556, UDP, UdpOptions::new()).unwrap();
    a.udp_mut(&hua)
        .send_to(b"err", (Address::V4([10, 0, 0, 2]), 9998))
        .unwrap();
    let _ = egress(&mut a, Time::from_millis(1), &mut da);
    let _ = b.poll(Time::from_millis(1), &mut db);
    assert_eq!(
        ingress(&mut a, Time::from_millis(2), &mut da),
        PollIngressSingleResult::SocketStateChanged
    );
    assert!(a.udp_mut(&hua).take_error().unwrap().is_some());

    // 2. The TCP user timeout expires silently on poll_egress.
    let hc = a
        .connect(
            Endpoint::from((Address::V4([10, 0, 0, 2]), 8080)),
            42000,
            TCP,
            TcpOptions::new().timeout(Some(Duration::from_secs(2))),
        )
        .unwrap();
    let _ = egress(&mut a, Time::from_millis(100), &mut da);
    // Drop the SYN in the pipe (blackhole network).
    db.rx.borrow_mut().clear();
    assert_eq!(a.tcp(&hc).status().unwrap().state, tcp::State::SynSent);
    let _ = egress(&mut a, Time::from_millis(5000), &mut da);
    assert_eq!(a.tcp(&hc).status().unwrap().state, tcp::State::Closed);
}

/// The public calls that move the clock.
#[derive(Clone, Copy, Debug)]
enum Poll {
    Whole,
    IngressSingle,
    Egress,
}

/// From the poll before to the late one. Shorter than the timers the calls
/// start, so one that starts early shows in `poll_at`.
const GAP: Duration = Duration::from_secs(3);

/// A client and a server with one connection, no frame on its way.
struct Connected {
    client: OwnedNet,
    server: OwnedNet,
    to_client: Pipe,
    to_server: Pipe,
    stream: TcpStream,
    now: Time,
}

impl Connected {
    fn new() -> Self {
        let (mut to_client, mut to_server) = pair_pipes(Medium::Ip);
        let mut client = network(&mut to_client, HardwareAddress::Ip, 9);
        let mut server = network(&mut to_server, HardwareAddress::Ip, 10);
        address(&mut client, 1);
        address(&mut server, 2);
        let _listener = server
            .listen(80, 1, TCP, TcpOptions::new().timestamps(true))
            .unwrap();
        let end = Endpoint::from((Address::V4([10, 0, 0, 2]), 80));
        let stream = client
            .connect(end, 42000, TCP, TcpOptions::new().timestamps(true))
            .unwrap();
        let mut w = Self {
            client,
            server,
            to_client,
            to_server,
            stream,
            now: Time::from_millis(1),
        };
        w.settle();
        assert_eq!(w.state(), tcp::State::Established);
        w
    }

    fn state(&self) -> tcp::State {
        self.client.tcp(&self.stream).status().unwrap().state
    }

    /// Whole polls on both sides, one second later each round.
    fn settle(&mut self) {
        for _ in 0..4 {
            self.now = self.now + Duration::from_secs(1);
            for _ in 0..4 {
                let _ = self.client.poll(self.now, &mut self.to_client);
                let _ = self.server.poll(self.now, &mut self.to_server);
            }
        }
    }

    /// Leaves the client owing an ICMP error its device does not take, then
    /// makes `poll` after [`GAP`]: it sends nothing.
    fn poll_late(&mut self, poll: Poll) {
        let socket = self.server.bind_udp(5000, UDP, UdpOptions::new()).unwrap();
        self.server
            .udp_mut(&socket)
            .send_to(b"knock", (Address::V4([10, 0, 0, 1]), 9999))
            .unwrap();
        let _ = self.server.poll(self.now, &mut self.to_server);
        self.to_client.full = true;
        let _ = self.client.poll(self.now, &mut self.to_client);
        self.now = self.now + GAP;
        match poll {
            Poll::Whole => {
                let _ = self.client.poll(self.now, &mut self.to_client);
            }
            Poll::IngressSingle => assert_eq!(
                ingress(&mut self.client, self.now, &mut self.to_client),
                PollIngressSingleResult::None
            ),
            Poll::Egress => {
                let _ = egress(&mut self.client, self.now, &mut self.to_client);
            }
        }
        assert!(self.to_server.rx.borrow().is_empty(), "{poll:?} sent");
        self.to_client.full = false;
    }

    /// Sends what the client owes; how long from now it wants a poll.
    fn due(&mut self) -> Option<Duration> {
        let _ = egress(&mut self.client, self.now, &mut self.to_client);
        self.client
            .poll_at(self.now)
            .map(|at| Duration::from_micros(at.as_micros() - self.now.as_micros()))
    }
}

const POLLS: [Poll; 3] = [Poll::Whole, Poll::IngressSingle, Poll::Egress];

#[test]
fn keep_alive_counts_from_the_latest_poll() {
    for poll in POLLS {
        let mut w = Connected::new();
        w.poll_late(poll);
        let options = w
            .client
            .tcp(&w.stream)
            .options()
            .unwrap()
            .keep_alive(Some(Duration::from_secs(10)));
        w.client.tcp_mut(&w.stream).set_options(options).unwrap();
        assert_eq!(w.due(), Some(Duration::from_millis(10_001)), "{poll:?}");
    }
}

#[test]
fn closing_in_fin_wait_2_waits_its_minute_from_the_latest_poll() {
    for poll in POLLS {
        let mut w = Connected::new();
        w.client.tcp_mut(&w.stream).shutdown().unwrap();
        w.settle();
        assert_eq!(w.state(), tcp::State::FinWait2);
        w.poll_late(poll);
        assert!(w.client.close(w.stream.clone()).is_ok());
        assert_eq!(w.due(), Some(Duration::from_millis(60_001)), "{poll:?}");
    }
}

/// The timestamp (RFC 7323) a TCP segment in an IPv4 packet carries.
fn timestamp_of(packet: &[u8]) -> u32 {
    assert_eq!((packet[0], packet[9]), (0x45, 6));
    let options = &packet[40..];
    let at = options.iter().position(|&kind| kind != 1).unwrap();
    assert_eq!(options[at..at + 2], [8, 10]);
    u32::from_be_bytes(options[at + 2..at + 6].try_into().unwrap())
}

#[test]
fn a_reset_carries_the_time_of_the_latest_poll() {
    for poll in POLLS {
        let mut w = Connected::new();
        w.client.tcp_mut(&w.stream).send(b"x").unwrap();
        let _ = egress(&mut w.client, w.now, &mut w.to_client);
        let (before, sent) = (w.now, timestamp_of(&w.to_server.rx.borrow()[0]));
        w.settle();
        w.poll_late(poll);
        assert!(w.client.abort(w.stream.clone()).is_ok());
        let _ = egress(&mut w.client, w.now, &mut w.to_client);
        let frames = w.to_server.rx.borrow();
        let reset = frames.iter().find(|f| f[9] == 6 && f[33] & 4 != 0).unwrap();
        let passed = timestamp_of(reset).wrapping_sub(sent);
        assert_eq!(
            u64::from(passed),
            w.now.as_millis() - before.as_millis(),
            "{poll:?}"
        );
    }
}
