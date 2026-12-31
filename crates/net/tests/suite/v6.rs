//! Two interfaces with IPv6 addresses on one in-memory link, Ethernet or
//! bare IP: duplicate address detection, neighbour discovery, the TCP
//! handshake, data, and a UDP datagram, through the whole stack; and every
//! frame on the link checked against the rules of RFC 894, RFC 2464 and
//! RFC 4861 it must keep.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::error::{
    AddressRefused, BindError, ConnectError, RecvError, UdpRecvError, UdpSendError,
};
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::{
    Net, OwnedNet, PollIngressSingleResult, PollResult, Route, TcpListener, TcpStream, UdpMetadata,
};

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv6Address};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp;
use fictionet_net::socket::udp::{SendRefusal, UdpBuffers, UdpError, UdpOptions};
use fictionet_net::socket::{LocalEndpoint, LocalPort};
use fictionet_net::time::Instant;

const TCP: TcpBuffers = super::memory::tcp_of(65535);
const UDP: UdpBuffers = super::memory::udp_of(8, 8192);

/// The least octets a UDP queue may hold.
const MIN: usize = fictionet_layer_udp::MIN_RECEIVE_BUFFER;

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

struct Pipe {
    log: Shared,
    rx: Shared,
    tx: Shared,
    medium: Medium,
    mtu: usize,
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
        self.log.borrow_mut().push_back(packet.clone());
        self.tx.borrow_mut().push_back(packet);
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: self.medium,
            max_transmission_unit: self.mtu,
            ..DeviceCapabilities::default()
        }
    }
}

const A: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0001;
const B: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0002;

fn v6(a: u128) -> Address {
    Address::v6(a)
}

/// A network that uses each device's MTU here, up to 9000.
fn net(device: &mut Pipe, last: u8, address: u128) -> OwnedNet {
    let hardware = match device.medium {
        Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last])),
        _ => HardwareAddress::Ip,
    };
    let mut net = Net::builder(hardware, super::secrets_of(u64::from(last), last))
        .packet_bytes(9000)
        .build(device, Instant::from_millis(0))
        .unwrap();
    let set = net.set_ip_addrs(&[Cidr::new(v6(address), 64).unwrap()]);
    let ip_mtu = match device.medium {
        Medium::Ethernet => device.mtu - 14,
        _ => device.mtu,
    };
    // A link of IP MTU under 1280 octets takes no IPv6 address.
    if ip_mtu >= 1280 {
        assert_eq!(set, Ok(()));
    } else {
        assert_eq!(set, Err(AddressRefused));
        assert!(net.ip_addrs().is_empty());
    }
    net
}

struct World {
    a: OwnedNet,
    b: OwnedNet,
    da: Pipe,
    db: Pipe,
    log: Shared,
    now: i64,
}

impl World {
    fn new(medium: Medium) -> Self {
        let mtu = match medium {
            Medium::Ethernet => 1514,
            _ => 1500,
        };
        Self::with_mtu(medium, mtu)
    }

    /// A world on a link of `mtu`.
    fn with_mtu(medium: Medium, mtu: usize) -> Self {
        let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let log: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let n = Rc::new(RefCell::new(0));
        let mut da = Pipe {
            frame: Vec::new(),
            log: log.clone(),
            rx: x.clone(),
            tx: y.clone(),
            medium,
            mtu,
            sent: n.clone(),
        };
        let mut db = Pipe {
            frame: Vec::new(),
            log: log.clone(),
            rx: y,
            tx: x,
            medium,
            mtu,
            sent: n,
        };
        let a = net(&mut da, 1, A);
        let b = net(&mut db, 2, B);
        World {
            a,
            b,
            da,
            db,
            log,
            now: 0,
        }
    }

    fn settle(&mut self) {
        let now = Instant::from_millis(self.now);
        for _ in 0..100 {
            self.a.poll(now, &mut self.da);
            self.b.poll(now, &mut self.db);
            if self.da.rx.borrow().is_empty() && self.db.rx.borrow().is_empty() {
                return;
            }
        }
        panic!("the link never went quiet");
    }

    /// Runs the world to `until` milliseconds, a poll every `step`.
    fn run(&mut self, until: i64, step: i64) {
        while self.now < until {
            self.now += step;
            self.settle();
        }
    }
}

/// A connection from `net` to `remote`, from `local`, with immediate ACKs.
fn connect(net: &mut OwnedNet, remote: Endpoint, local: impl Into<LocalEndpoint>) -> TcpStream {
    net.connect(remote, local, TCP, TcpOptions::new().ack_delay(None))
        .unwrap()
}

/// A listener of `net` on port 80 with immediate ACKs.
fn listen(net: &mut OwnedNet) -> TcpListener {
    net.listen(80, 1, TCP, TcpOptions::new().ack_delay(None))
        .unwrap()
}

/// The connection `listener` took, its listener closed at once as the old
/// listening socket became the connection.
fn accept(net: &mut OwnedNet, mut listener: TcpListener) -> TcpStream {
    let stream = net
        .accept(&mut listener)
        .unwrap()
        .expect("the handshake is done");
    net.close(listener).unwrap();
    stream
}

/// The checks every Ethernet frame on the link must pass: at least 60
/// octets, the padding zeros (RFC 894, RFC 2464), and for IPv6 the
/// version, the payload length within the frame, a multicast destination
/// mapped as RFC 2464 section 7 says, and for Neighbor Discovery a Hop
/// Limit of 255 (RFC 4861).
fn check_frames(log: &Shared) -> (usize, usize) {
    let mut nd = 0;
    let mut v6 = 0;
    for f in log.borrow().iter() {
        assert!(
            f.len() >= 60,
            "RFC 894: the minimum frame, {} octets",
            f.len()
        );
        let kind = u16::from_be_bytes([f[12], f[13]]);
        if kind != 0x86dd {
            continue;
        }
        v6 += 1;
        let p = &f[14..];
        assert_eq!(p[0] >> 4, 6);
        let end = 40 + usize::from(u16::from_be_bytes([p[4], p[5]]));
        assert!(end <= p.len());
        assert!(p[end..].iter().all(|&b| b == 0), "padding of zeros");
        let destination = u128::from_be_bytes(p[24..40].try_into().unwrap());
        if destination >> 120 == 0xff {
            let g = destination.to_be_bytes();
            assert_eq!(&f[..6], &[0x33, 0x33, g[12], g[13], g[14], g[15]]);
        }
        if p[6] == 58 && (133..=137).contains(&p[40]) {
            nd += 1;
            assert_eq!(p[7], 255, "RFC 4861: Hop Limit 255");
        }
    }
    (nd, v6)
}

fn exchange(medium: Medium) {
    let mut w = World::new(medium);
    let listener = listen(&mut w.b);
    let client = connect(&mut w.a, Endpoint::from((v6(B), 80)), (v6(A), 10000));
    w.run(3000, 50);
    assert!(
        w.a.tcp(&client).status().unwrap().may_send,
        "the handshake over IPv6"
    );
    let server = accept(&mut w.b, listener);
    assert_eq!(
        w.b.tcp(&server).status().unwrap().state,
        tcp::State::Established
    );
    let mut sink = vec![0; 65535];
    for round in 0..20 {
        w.now += 1;
        let data: Vec<u8> = (0..1000).map(|i| (i + round) as u8).collect();
        assert_eq!(w.a.tcp_mut(&client).send(&data).unwrap(), 1000);
        w.settle();
        let n = w.b.tcp_mut(&server).recv(&mut sink).unwrap();
        assert_eq!(&sink[..n], &data[..]);
        w.settle();
    }
    let ua = w.a.bind_udp(5000, UDP, UdpOptions::new()).unwrap();
    let ub = w.b.bind_udp(5001, UDP, UdpOptions::new()).unwrap();
    w.now += 1;
    w.a.udp_mut(&ua)
        .send_to(&[9; 4], Endpoint::from((v6(B), 5001)))
        .unwrap();
    w.settle();
    let (n, meta) = w.b.udp_mut(&ub).recv_from(&mut sink).unwrap();
    assert_eq!(n, 4);
    assert_eq!(meta.endpoint().port, 5000);
    if matches!(medium, Medium::Ethernet) {
        let (nd, v6) = check_frames(&w.log);
        assert!(
            nd >= 4,
            "tests of both addresses, a solicitation and its answer"
        );
        assert!(v6 > nd);
    }
}

#[test]
fn over_ethernet() {
    exchange(Medium::Ethernet);
}

#[test]
fn over_ip() {
    exchange(Medium::Ip);
}

#[test]
fn nothing_leaves_from_a_tentative_address() {
    let mut w = World::new(Medium::Ethernet);
    // The address is under test: it is no source the host chooses, and a
    // connection that names it waits (RFC 4862 section 5.4).
    let b = Endpoint::from((v6(B), 80));
    assert_eq!(w.a.source_address(v6(B)), None);
    assert_eq!(
        w.a.connect(b, 10000, TCP, TcpOptions::new()).err(),
        Some(ConnectError::Unaddressable)
    );
    let _client = connect(&mut w.a, b, (v6(A), 10000));
    w.run(500, 50);
    for f in w.log.borrow().iter() {
        if u16::from_be_bytes([f[12], f[13]]) == 0x86dd {
            let source = u128::from_be_bytes(f[22..38].try_into().unwrap());
            let p = &f[14..];
            let nd = p[6] == 58 && (133..=137).contains(&p[40]);
            assert!(
                nd || source != A,
                "RFC 4862 5.4: no packet from a tentative address"
            );
        }
    }
}

#[test]
fn dad_completion_drains_link_owed_up_without_busy_poll() {
    let mut w = World::new(Medium::Ethernet);
    let _client = connect(&mut w.a, Endpoint::from((v6(B), 80)), (v6(A), 10000));

    // Poll strictly when poll_at asks, up to 1000 ms (DAD RetransTimer).
    let mut now_us: i64 = 0;
    let mut steps = 0usize;
    loop {
        let ts = Instant::from_micros(now_us);
        w.a.poll(ts, &mut w.da);
        let wake = w.a.poll_at(ts);
        if now_us >= 1_000_000 {
            assert!(
                wake.is_none_or(|t| t.total_micros() > now_us),
                "poll_at must not busy-poll after DAD completes (got {wake:?} at {now_us} us)"
            );
            break;
        }
        let next = wake.expect("DAD deadline must be scheduled by poll_at");
        assert!(
            next.total_micros() <= 1_000_000,
            "DAD deadline must wake at or before 1000 ms (got {next:?})"
        );
        assert!(
            next.total_micros() > now_us,
            "poll_at must advance past {now_us} us (got {next:?})"
        );
        now_us = next.total_micros();
        steps += 1;
        assert!(steps < 32, "too many polls before DAD completion");
    }

    // At 1000 ms, DAD finished and the deferred TCP connect immediately
    // triggered a Neighbor Solicitation from the assigned address A.
    let sent_ns_from_a = w.log.borrow().iter().any(|f| {
        f.len() >= 60
            && u16::from_be_bytes([f[12], f[13]]) == 0x86dd
            && u128::from_be_bytes(f[22..38].try_into().unwrap()) == A
            && f[20] == 58
            && f[54] == 135
    });
    assert!(
        sent_ns_from_a,
        "deferred IPv6 connect should solicit peer right at 1000 ms DAD completion"
    );
}

#[test]
fn medium_ip_ipv6_install_does_not_busy_poll() {
    let mut w = World::new(Medium::Ip);
    let ts = Instant::from_millis(0);
    // The address's record reaches IP at the first poll's pull.
    let _ = w.a.poll(ts, &mut w.da);
    assert_eq!(
        w.a.poll_at(ts),
        None,
        "immediate IPv6 assignment on Medium::Ip must drain owed_up without busy-polling"
    );
}

/// Computes an ICMPv6 checksum over IPv6 `src`, `dst`, next-header 58, and `icmp`.
fn icmpv6_checksum(src: u128, dst: u128, icmp: &[u8]) -> u16 {
    let mut sum: u32 = 0;
    let mut add = |bytes: &[u8]| {
        for pair in bytes.chunks(2) {
            let w = (u32::from(pair[0]) << 8) | u32::from(*pair.get(1).unwrap_or(&0));
            sum += w;
        }
    };
    add(&src.to_be_bytes());
    add(&dst.to_be_bytes());
    add(&(icmp.len() as u32).to_be_bytes());
    add(&[0, 0, 0, 58]);
    add(icmp);
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

/// Builds a 60+-byte Ethernet frame carrying an ICMPv6 packet.
pub fn eth_icmpv6(
    dst_mac: [u8; 6],
    src_mac: [u8; 6],
    src: u128,
    dst: u128,
    mut icmp: Vec<u8>,
) -> Vec<u8> {
    icmp[2] = 0;
    icmp[3] = 0;
    let csum = icmpv6_checksum(src, dst, &icmp);
    icmp[2..4].copy_from_slice(&csum.to_be_bytes());
    let mut f = Vec::with_capacity(14 + 40 + icmp.len());
    f.extend_from_slice(&dst_mac);
    f.extend_from_slice(&src_mac);
    f.extend_from_slice(&0x86ddu16.to_be_bytes());
    f.extend_from_slice(&[0x60, 0, 0, 0]);
    f.extend_from_slice(&(icmp.len() as u16).to_be_bytes());
    f.push(58); // ICMPv6
    f.push(255); // ND requires hop limit 255
    f.extend_from_slice(&src.to_be_bytes());
    f.extend_from_slice(&dst.to_be_bytes());
    f.extend_from_slice(&icmp);
    if f.len() < 60 {
        f.resize(60, 0);
    }
    f
}

fn is_ns_from_a_for(frame: &[u8], target: u128) -> bool {
    frame.len() >= 78
        && u16::from_be_bytes([frame[12], frame[13]]) == 0x86dd
        && u128::from_be_bytes(frame[22..38].try_into().unwrap()) == A
        && frame[20] == 58
        && frame[54] == 135
        && u128::from_be_bytes(frame[62..78].try_into().unwrap()) == target
}

#[test]
fn exhausted_neighbour_resolution_reports_the_waiting_udp_datagram() {
    let mut w = World::new(Medium::Ethernet);
    w.run(2000, 100);
    let socket =
        |net: &mut OwnedNet, port: u16| net.bind_udp(port, UDP, UdpOptions::new()).unwrap();
    let silent = B + 1;
    let to_silent = Endpoint::new(v6(silent), 5002);
    let waiting = socket(&mut w.a, 5000);
    w.a.udp_mut(&waiting)
        .send_to(b"waiting", to_silent)
        .unwrap();
    let also_waiting = socket(&mut w.a, 5003);
    w.a.udp_mut(&also_waiting)
        .send_to(b"also waiting", to_silent)
        .unwrap();
    let unrelated = socket(&mut w.a, 5001);
    w.a.udp_mut(&unrelated)
        .send_to(b"reachable", Endpoint::new(v6(B), 5002))
        .unwrap();
    let receiver = socket(&mut w.b, 5002);
    w.log.borrow_mut().clear();

    w.settle();
    assert!(w.a.udp_mut(&waiting).take_error().unwrap().is_none());
    w.run(6000, 100);

    assert_eq!(
        w.log
            .borrow()
            .iter()
            .filter(|f| is_ns_from_a_for(f, silent))
            .count(),
        3,
        "the silent neighbour used all three solicitations"
    );
    let data =
        w.b.udp_mut(&receiver)
            .recv_from_with(|d, _| d.to_vec())
            .unwrap();
    assert_eq!(data, b"reachable");
    assert!(w.a.udp_mut(&unrelated).take_error().unwrap().is_none());
    for handle in [waiting, also_waiting] {
        let mut socket = w.a.udp_mut(&handle);
        let error = socket
            .take_error()
            .unwrap()
            .expect("each waiting datagram gets an ICMPv6 error");
        let UdpError::Icmp(error) = error else {
            panic!("not an ICMP error: {error:?}");
        };
        assert_eq!((error.kind, error.code), (1, 3));
        assert!(socket.take_error().unwrap().is_none());
    }
}

#[test]
fn exhausted_neighbour_resolution_reports_a_soft_tcp_error() {
    let mut w = World::new(Medium::Ethernet);
    w.run(2000, 100);
    let silent = B + 1;
    let client = connect(&mut w.a, Endpoint::from((v6(silent), 80)), 49152);
    w.log.borrow_mut().clear();

    w.settle();
    assert!(w.a.tcp_mut(&client).take_error().unwrap().is_none());
    w.run(6000, 100);

    assert_eq!(
        w.log
            .borrow()
            .iter()
            .filter(|f| is_ns_from_a_for(f, silent))
            .count(),
        3,
        "the silent neighbour used all three solicitations"
    );
    assert_eq!(
        w.a.tcp(&client).status().unwrap().state,
        tcp::State::SynSent
    );
    let error =
        w.a.tcp_mut(&client)
            .take_error()
            .unwrap()
            .expect("TCP gets a soft ICMPv6 error");
    assert_eq!((error.kind, error.code), (1, 3));
}

/// The times from `from` to `until`, a poll every 100 ms, at which A asks for `target`.
fn asked(w: &mut World, target: u128, from: i64, until: i64) -> Vec<i64> {
    let mut asked = Vec::new();
    for ms in (from..until).step_by(100) {
        w.log.borrow_mut().clear();
        w.a.poll(Instant::from_millis(ms), &mut w.da);
        if w.log.borrow().iter().any(|f| is_ns_from_a_for(f, target)) {
            asked.push(ms);
        }
    }
    asked
}

/// A failed lookup deletes the entry (RFC 4861 section 7.3.3), and the next
/// packet starts address resolution anew (section 7.2.2): a host that is back
/// gets the first datagram sent after the failure.
#[test]
fn a_datagram_after_a_failed_lookup_starts_the_next_lookup_at_once() {
    let mut w = World::new(Medium::Ethernet);
    w.run(1900, 100);
    let sender = w.a.bind_udp(5000, UDP, UdpOptions::new()).unwrap();
    let receiver = w.b.bind_udp(5002, UDP, UdpOptions::new()).unwrap();
    let to = Endpoint::new(v6(B), 5002);
    w.a.udp_mut(&sender).send_to(b"lost", to).unwrap();
    assert_eq!(asked(&mut w, B, 2000, 5100), [2000, 3000, 4000]);
    assert!(w.a.udp_mut(&sender).take_error().unwrap().is_some());

    // B heard nothing till now.
    w.db.rx.borrow_mut().clear();
    w.a.udp_mut(&sender).send_to(b"again", to).unwrap();
    w.now = 5100;
    w.settle();

    let data =
        w.b.udp_mut(&receiver)
            .recv_from_with(|d, _| d.to_vec())
            .unwrap();
    assert_eq!(data, b"again");
}

/// "A node MUST NOT send Neighbor Solicitations to the same neighbor more
/// frequently than once every RetransTimer milliseconds" (RFC 4861 section
/// 7.3.3), here a second: two programs that send all the time to a host that
/// never answers cost no more, from one failed lookup to the next too.
#[test]
fn steady_senders_to_a_silent_neighbour_cost_one_solicitation_a_second() {
    let mut w = World::new(Medium::Ethernet);
    w.run(1900, 100);
    let silent = B + 1;
    let senders = [5000, 5001].map(|port| w.a.bind_udp(port, UDP, UdpOptions::new()).unwrap());
    let mut asked = Vec::new();
    for ms in (2000..62_000).step_by(7) {
        for sender in &senders {
            let _ = w.a.udp_mut(sender).take_error();
            let _ =
                w.a.udp_mut(sender)
                    .send_to(b"anyone?", Endpoint::new(v6(silent), 5002));
        }
        w.log.borrow_mut().clear();
        w.a.poll(Instant::from_millis(ms), &mut w.da);
        let solicitations = w
            .log
            .borrow()
            .iter()
            .filter(|f| is_ns_from_a_for(f, silent))
            .count();
        asked.extend(vec![ms; solicitations]);
    }
    assert!(
        asked.windows(2).all(|two| two[1] - two[0] >= 1000),
        "{asked:?}"
    );
    assert!(asked.len() >= 50, "lookups go on: {asked:?}");
}

/// The SYN that waited for a failed lookup is lost with it. The next one goes
/// when the retransmission timer says so (RFC 9293 section 3.8.1), and each
/// starts one lookup.
#[test]
fn a_syn_that_waited_for_a_failed_lookup_is_lost() {
    let mut w = World::new(Medium::Ethernet);
    w.run(1900, 100);
    let silent = B + 1;
    let client = connect(&mut w.a, Endpoint::from((v6(silent), 80)), 49152);
    let asked = asked(&mut w, silent, 2000, 20_000);
    assert_eq!(asked[..3], [2000, 3000, 4000]);
    assert!(asked[3] >= 6000, "asked again at {asked:?}");
    assert!(asked.len() <= 9, "asked at {asked:?}");
    assert_eq!(
        w.a.tcp(&client).status().unwrap().state,
        tcp::State::SynSent
    );
}

#[test]
fn same_ms_sync6_unblocks_a_deferred_tcp_socket_and_gives_udp_the_address() {
    // 1. TCP deferred at t=0 during DAD: at t=1000 ms, drain_link completes DAD,
    //    sync6() -> sync_sockets_slow() -> link_resolved_cold() updates ip.host.v6
    //    and unblocks TCP immediately inside the same poll(1000 ms).
    let mut w_tcp = World::new(Medium::Ethernet);
    let _client = connect(&mut w_tcp.a, Endpoint::from((v6(B), 80)), (v6(A), 10000));
    w_tcp.a.poll(Instant::from_millis(0), &mut w_tcp.da);
    w_tcp.log.borrow_mut().clear();
    w_tcp.a.poll(Instant::from_millis(1000), &mut w_tcp.da);
    assert!(
        w_tcp.log.borrow().iter().any(|f| is_ns_from_a_for(f, B)),
        "TCP deferred during DAD must wake at t=1000 ms when sync6() succeeds"
    );

    // 2. UDP: two datagrams, one that names no source and one that names the
    //    unspecified address, are queued while the host has an assigned one,
    //    which it gives up and is given back before a poll. Each goes from the
    //    address given up or not at all, so neither waits for the test that
    //    starts at t=1000 ms. The poll that ends the test at t=2000 ms gives
    //    UDP the address (sync6() -> sync_sockets_slow()): a send after it
    //    emits an NS for B in the same millisecond.
    let mut w_udp = World::new(Medium::Ethernet);
    let uh = w_udp.a.bind_udp(5000, UDP, UdpOptions::new()).unwrap();
    w_udp.a.poll(Instant::from_millis(0), &mut w_udp.da);
    w_udp.a.poll(Instant::from_millis(1000), &mut w_udp.da);
    let to = Endpoint::from((v6(B), 5001));
    w_udp.a.udp_mut(&uh).send_to(b"no", to).unwrap();
    let zero = UdpMetadata::new(to, Some(v6(0)));
    w_udp.a.udp_mut(&uh).send_to(b"hi", zero).unwrap();
    let own = w_udp.a.ip_addrs().to_vec();
    w_udp.a.set_ip_addrs(&[]).unwrap();
    w_udp.a.set_ip_addrs(&own).unwrap();
    w_udp.log.borrow_mut().clear();
    let ns_for_b = |w: &World| w.log.borrow().iter().any(|f| is_ns_from_a_for(f, B));
    w_udp.a.poll(Instant::from_millis(1000), &mut w_udp.da);
    w_udp.a.poll(Instant::from_millis(1999), &mut w_udp.da);
    let lost = UdpError::Refused(SendRefusal::Arguments);
    let told = w_udp.a.udp_mut(&uh).take_error();
    assert_eq!(told, Ok(Some(lost)));
    assert_eq!(w_udp.a.udp(&uh).status().unwrap().send_queue, 0);
    let early = w_udp.a.udp_mut(&uh).send_to(b"hi", zero);
    assert_eq!(
        early,
        Err(UdpSendError::Unaddressable),
        "DAD is not complete"
    );
    w_udp.a.poll(Instant::from_millis(2000), &mut w_udp.da);
    assert!(!ns_for_b(&w_udp), "neither datagram goes");
    w_udp.a.udp_mut(&uh).send_to(b"hi", zero).unwrap();
    w_udp.a.poll(Instant::from_millis(2000), &mut w_udp.da);
    assert!(
        ns_for_b(&w_udp),
        "UDP must see source6 from sync6() in the poll that ends DAD"
    );
}

#[test]
fn split_poll_ingress_ra_and_maintenance_dad_wake_deferred_v6_socket() {
    // Part 1: a poll of no frame at 1000 ms finishes DAD and runs sync6() (bumping
    // config_gen); poll_egress(1000 ms) at the exact same timestamp must wake
    // the deferred socket via sync_sockets_slow -> link_resolved_cold.
    let mut w = World::new(Medium::Ethernet);
    let _client = connect(&mut w.a, Endpoint::from((v6(B), 80)), (v6(A), 10001));
    w.a.poll(Instant::from_millis(0), &mut w.da);
    w.log.borrow_mut().clear();
    let _ =
        w.a.poll_ingress_single(Instant::from_millis(1000), &mut super::NoFrames);
    w.a.poll_egress(Instant::from_millis(1000), &mut w.da);
    assert!(
        w.log.borrow().iter().any(|f| is_ns_from_a_for(f, B)),
        "a poll of no frame and poll_egress at 1000 ms must wake deferred IPv6 socket"
    );

    // Part 2: at t=1500 ms, a UDP datagram to on-link router fe80::ff is
    // deferred at deferred_at=1500 (unresolved MAC). A Router Advertisement
    // from fe80::ff with SLLA arrives in poll_ingress_single at the EXACT SAME
    // timestamp (1500 ms), invoking sync6() -> link_resolved_cold() and setting
    // default router gateway6 (bumping config_gen). poll_egress at the exact
    // same timestamp must immediately transmit BOTH the previously deferred
    // datagram to fe80::ff AND a new off-link datagram to 2001:db8::99!
    let mut w2 = World::new(Medium::Ethernet);
    w2.a.poll(Instant::from_millis(0), &mut w2.da);
    w2.a.poll(Instant::from_millis(1000), &mut w2.da);
    let router_ip: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_00ff;
    let router_mac = [2, 0, 0, 0, 0, 0xff];
    let off_link = v6(0x2001_0db8_0000_0000_0000_0000_0000_0099);
    let uh = w2.a.bind_udp(5000, UDP, UdpOptions::new()).unwrap();
    w2.a.udp_mut(&uh)
        .send_to(b"onlink", Endpoint::from((v6(router_ip), 5001)))
        .unwrap();
    let t = Instant::from_millis(1500);
    w2.a.poll_egress(t, &mut w2.da);
    w2.log.borrow_mut().clear();

    // Deliver a valid Router Advertisement from fe80::ff with SLLA 02:00:00:00:00:ff
    // at the exact same timestamp t = 1500 ms.
    let mut ra = vec![
        134, 0, 0, 0, // Type=134 (RA), Code=0, Checksum=0
        64, 0, 0, 60, // CurHopLimit=64, Flags=0, RouterLifetime=60s
        0, 0, 0, 0, // ReachableTime=0
        0, 0, 0, 0, // RetransTimer=0
        1, 1, // Option: Source Link-Layer Address (type=1, len=1*8)
    ];
    ra.extend_from_slice(&router_mac);
    let all_nodes: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0001;
    let ra_frame = eth_icmpv6(
        [0x33, 0x33, 0, 0, 0, 1],
        router_mac,
        router_ip,
        all_nodes,
        ra,
    );
    w2.da.rx.borrow_mut().push_back(ra_frame);
    w2.a.poll_ingress_single(t, &mut w2.da);
    // Also enqueue an off-link datagram that depends on the RA's default router.
    w2.a.udp_mut(&uh)
        .send_to(b"ra!", Endpoint::from((off_link, 5001)))
        .unwrap();
    w2.a.poll_egress(t, &mut w2.da);
    let udp_to_router = w2
        .log
        .borrow()
        .iter()
        .filter(|f| {
            f.len() >= 60
                && f[0..6] == router_mac
                && u16::from_be_bytes([f[12], f[13]]) == 0x86dd
                && f[20] == 17
        })
        .count();
    assert_eq!(
        udp_to_router, 2,
        "poll_ingress_single(RA) + poll_egress at same ms must emit both deferred and off-link UDP"
    );
}

#[test]
fn a_solicitation_from_an_unresolved_peer_does_not_block_egress() {
    let mut w = World::new(Medium::Ethernet);
    // Complete DAD on both A and B and resolve B's MAC on A via NA.
    w.a.poll(Instant::from_millis(0), &mut w.da);
    w.a.poll(Instant::from_millis(1000), &mut w.da);
    let uh = w.a.bind_udp(5000, UDP, UdpOptions::new()).unwrap();

    // Pre-populate A's Neighbor Cache for B (02:00:00:00:00:02) via an NS with SLLA.
    let mut ns_b = vec![135, 0, 0, 0, 0, 0, 0, 0];
    ns_b.extend_from_slice(&A.to_be_bytes());
    ns_b.extend_from_slice(&[1, 1, 2, 0, 0, 0, 0, 2]); // SLLA = B's MAC
    let ns_b_frame = eth_icmpv6([2, 0, 0, 0, 0, 1], [2, 0, 0, 0, 0, 2], B, A, ns_b);
    w.da.rx.borrow_mut().push_back(ns_b_frame);
    w.a.poll(Instant::from_millis(1100), &mut w.da);

    // Now inject a unicast NS from unknown peer C (fe80::99) with NO SLLA option.
    // The link starts no resolution for a peer's solicitation and owes C no
    // answer.
    let c_ip: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0099;
    let mut ns_c = vec![135, 0, 0, 0, 0, 0, 0, 0];
    ns_c.extend_from_slice(&A.to_be_bytes());
    let ns_c_frame = eth_icmpv6([2, 0, 0, 0, 0, 1], [2, 0, 0, 0, 0, 0x99], c_ip, A, ns_c);
    w.da.rx.borrow_mut().push_back(ns_c_frame);
    w.a.poll(Instant::from_millis(1200), &mut w.da);
    w.log.borrow_mut().clear();

    // Send a UDP datagram to resolved peer B: egress goes.
    w.a.udp_mut(&uh)
        .send_to(b"live", Endpoint::from((v6(B), 5001)))
        .unwrap();
    w.a.poll(Instant::from_millis(1200), &mut w.da);
    let sent_udp_to_b = w.log.borrow().iter().any(|f| {
        f.len() >= 60
            && f[0..6] == [2, 0, 0, 0, 0, 2]
            && u16::from_be_bytes([f[12], f[13]]) == 0x86dd
            && f[20] == 17
    });
    assert!(
        sent_udp_to_b,
        "a solicitation from an unresolved peer must not block UDP/TCP egress to resolved peers"
    );
}

#[test]
fn want_wake_timer_drains_via_needs_ip_drain_without_busy_poll() {
    // Item 25: sending from a tentative IPv6 source triggers `Ip::header_for -> Sending::Later`
    // -> `Ip::want`, scheduling `ip.host.want_wake = now + 1000`. Once `now >= want_wake`,
    // `Stack::needs_ip_drain()` MUST return true so `prepare_ip()` clears `want_wake = u64::MAX`
    // and `poll_at` never busy-polls at `now`.
    let mut w = World::new(Medium::Ethernet);
    let _client = connect(
        &mut w.a,
        Endpoint::from((v6(B), 80)),
        LocalEndpoint::from((v6(A), 10005)),
    );

    // t = 0: A is tentative, so TCP SYN triggers ip.want(0) -> want_wake = 1000 ms.
    w.a.poll(Instant::from_millis(0), &mut w.da);
    // t = 1000: DAD finishes AND want_wake (1000 ms) is due.
    let t1000 = Instant::from_millis(1000);
    w.a.poll(t1000, &mut w.da);
    let wake = w.a.poll_at(t1000);
    assert!(
        wake.is_none_or(|t| t > t1000),
        "Item 25: expired ip.host.want_wake must drain inside poll(1000) without busy-polling (got {wake:?})"
    );
}

#[test]
fn ipv6_tcp_bulk_transfer_can_use_the_device_mtu() {
    for (medium, frame_mtu, ip_mtu) in [(Medium::Ethernet, 1514, 1500), (Medium::Ip, 9000, 9000)] {
        let mut w = World::with_mtu(medium, frame_mtu);
        let listener = listen(&mut w.b);
        let client = connect(&mut w.a, Endpoint::from((v6(B), 80)), (v6(A), 10006));
        w.run(3000, 50);
        let server = accept(&mut w.b, listener);
        assert_eq!(
            w.b.tcp(&server).status().unwrap().state,
            tcp::State::Established
        );

        let payload: Vec<u8> = (0..10_000usize).map(|i| (i & 0xff) as u8).collect();
        let mut sent = 0usize;
        let mut received = Vec::with_capacity(payload.len());
        let mut buf = [0u8; 4096];
        for _ in 0..200 {
            if sent < payload.len() {
                let n = w.a.tcp_mut(&client).send(&payload[sent..]).unwrap();
                sent += n;
            }
            w.now += 5;
            w.settle();
            while let Ok(n) = w.b.tcp_mut(&server).recv(&mut buf) {
                if n == 0 {
                    break;
                }
                received.extend_from_slice(&buf[..n]);
            }
            if received.len() == payload.len() {
                break;
            }
        }
        assert_eq!(received, payload);

        let frames = w.log.borrow();
        let tcp_packets = frames.iter().filter_map(|frame| {
            let ip = if medium == Medium::Ethernet {
                frame.get(14..)?
            } else {
                frame.as_slice()
            };
            (ip.len() >= 60 && ip[0] >> 4 == 6 && ip[6] == 6).then_some(ip)
        });
        let mut handshake = 0;
        let mut largest = 0;
        for ip in tcp_packets {
            let len = 40 + usize::from(u16::from_be_bytes([ip[4], ip[5]]));
            largest = largest.max(len);
            assert!(len <= ip_mtu);
            let tcp = &ip[40..len];
            if tcp[13] & 0x02 != 0 {
                let header_end = usize::from(tcp[12] >> 4) * 4;
                let options = fictionet_proto_tcp::segment::options(&tcp[20..header_end]).unwrap();
                assert_eq!(options.mss.map(usize::from), Some(ip_mtu - 60));
                handshake |= if tcp[13] & 0x10 == 0 { 1 } else { 2 };
            }
        }
        assert_eq!(handshake, 3, "both SYN and SYN,ACK were observed");
        assert!(
            largest > 1280,
            "{medium:?} {frame_mtu}: largest was {largest}"
        );
    }
}

fn offer_router_mtu(w: &mut World, mtu: u32) {
    let router_ip: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_00ff;
    let router_mac = [2, 0, 0, 0, 0, 0xff];
    let mut ra = vec![
        134, 0, 0, 0, // Type 134, Code 0, Checksum
        0, 0, 0, 60, // Router Lifetime 60 s
        0, 0, 0, 0, // Reachable Time
        0, 0, 0, 0, // Retrans Timer
        1, 1, // Source Link-Layer Address
    ];
    ra.extend_from_slice(&router_mac);
    ra.extend_from_slice(&[5, 1, 0, 0]); // MTU option
    ra.extend_from_slice(&mtu.to_be_bytes());
    let all_nodes: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0001;
    let frame = eth_icmpv6(
        [0x33, 0x33, 0, 0, 0, 1],
        router_mac,
        router_ip,
        all_nodes,
        ra,
    );
    w.da.rx.borrow_mut().push_back(frame);
    w.now += 1;
    w.settle();
}

#[test]
fn router_advertisement_mtu_above_interface_is_ignored() {
    let mut w = World::with_mtu(Medium::Ethernet, 1414);
    w.run(2000, 100);
    let configured = w.a.udp_max_sizes(v6(A), v6(B), 0);
    assert_eq!(configured.1, 1360);

    offer_router_mtu(&mut w, 1280);
    let reduced = w.a.udp_max_sizes(v6(A), v6(B), 0);
    assert_eq!(reduced.1, 1240);
    offer_router_mtu(&mut w, 1500);
    assert_eq!(w.a.udp_max_sizes(v6(A), v6(B), 0), reduced);
    offer_router_mtu(&mut w, 1400);
    assert_eq!(w.a.udp_max_sizes(v6(A), v6(B), 0), configured);
}

/// A datagram queued while it fit, dropped when the link's MTU fell below
/// it, is a refusal its socket reads (Linux's error queue, local origin
/// `EMSGSIZE` with the MTU): it is not lost without a word.
#[test]
fn a_queued_datagram_the_link_no_longer_carries_is_a_refusal_its_socket_reads() {
    let mut w = World::new(Medium::Ethernet);
    w.run(2000, 100);
    let ua = w.a.bind_udp(5000, UDP, UdpOptions::new()).unwrap();
    w.a.udp_mut(&ua)
        .send_to(&[7; 1300], Endpoint::from((v6(B), 5001)))
        .unwrap();
    offer_router_mtu(&mut w, 1280);
    assert_eq!(
        w.a.udp_mut(&ua).take_error().unwrap(),
        Some(UdpError::Refused(SendRefusal::TooLarge(1240)))
    );
    assert_eq!(w.a.udp_mut(&ua).take_error().unwrap(), None, "read once");
}

#[test]
fn a_router_advertisement_s_mtu_is_used() {
    // RFC 4861 6.3.4: "hosts SHOULD copy the option's value into LinkMTU".
    // After an advertisement with an MTU option of 1280, no IPv6 packet over
    // 1280 octets leaves, and a small one still goes.
    let mut w = World::new(Medium::Ethernet);
    w.run(2000, 100);
    offer_router_mtu(&mut w, 1280);
    let ua = w.a.bind_udp(5000, UDP, UdpOptions::new()).unwrap();
    let _u2 = w.b.bind_udp(5001, UDP, UdpOptions::new()).unwrap();
    w.log.borrow_mut().clear();
    let _ =
        w.a.udp_mut(&ua)
            .send_to(&[7; 1300], Endpoint::from((v6(B), 5001)));
    w.now += 1;
    w.settle();
    w.a.udp_mut(&ua)
        .send_to(&[8; 4], Endpoint::from((v6(B), 5001)))
        .unwrap();
    w.now += 1;
    w.settle();
    let mut small = 0;
    for f in w.log.borrow().iter() {
        if u16::from_be_bytes([f[12], f[13]]) != 0x86dd {
            continue;
        }
        let p = &f[14..];
        let length = 40 + usize::from(u16::from_be_bytes([p[4], p[5]]));
        assert!(length <= 1280, "an IPv6 packet of {length} octets left");
        let source = u128::from_be_bytes(p[8..24].try_into().unwrap());
        if (source == A) && (p[6] == 17) {
            small += 1;
        }
    }
    assert_eq!(small, 1, "the small datagram went");
}

#[test]
fn ethernet_refuses_queued_ipv6_datagrams_when_the_link_mtu_disables_ipv6() {
    for bind_address in [None, Some(v6(A))] {
        // A UDP socket of queues of one datagram and the least octets a
        // UDP queue may hold.
        let one = super::memory::udp_of(1, MIN);
        let mut w = World::with_mtu(Medium::Ethernet, 1279 + 14);
        w.a.set_any_ip(bind_address.is_some());
        let local = match bind_address {
            Some(address) => LocalEndpoint::from((address, 5000)),
            None => LocalEndpoint::from(5000),
        };
        let handle = w.a.bind_udp(local, one, UdpOptions::new()).unwrap();
        let mut socket = w.a.udp_mut(&handle);
        assert_eq!(
            socket.send_to(b"small", Endpoint::new(v6(B), 5001)),
            Err(UdpSendError::Unaddressable)
        );
        assert!(socket.status().unwrap().can_send);
        assert_eq!(socket.status().unwrap().send_queue, 0);

        w.settle();
        assert!(w.a.udp(&handle).status().unwrap().can_send);
        assert!(w.log.borrow().is_empty());
    }
}

#[test]
fn device_mtu_above_the_stack_ceiling_still_constructs_an_interface() {
    for (medium, mtu) in [(Medium::Ip, 65_536), (Medium::Ethernet, 65_550)] {
        let mut w = World::with_mtu(medium, mtu);
        w.settle();
    }
}

/// While the host's only IPv6 address is under its duplicate test, a send
/// that names no source has none (RFC 4862 section 5.4: a tentative address
/// is not assigned to an interface): it is refused at the call and queues
/// nothing, as Linux refuses it (EADDRNOTAVAIL: `ipv6_dev_get_saddr` in
/// net/ipv6/addrconf.c skips a tentative address, and `udpv6_sendmsg`
/// returns its error). Once the test ends the send goes.
#[test]
fn a_udp_send_while_the_address_is_tentative_is_refused_and_goes_once_it_is_assigned() {
    let mut w = World::new(Medium::Ethernet);
    let uh = w.a.bind_udp(5000, UDP, UdpOptions::new()).unwrap();
    let bh = w.b.bind_udp(5001, UDP, UdpOptions::new()).unwrap();
    let to = Endpoint::from((v6(B), 5001));
    w.a.poll(Instant::from_millis(0), &mut w.da);
    assert_eq!(
        w.a.udp_mut(&uh).send_to(b"early", to),
        Err(UdpSendError::Unaddressable)
    );
    assert_eq!(w.a.udp(&uh).status().unwrap().send_queue, 0);
    w.a.poll(Instant::from_millis(0), &mut w.da);
    let wake = w.a.poll_at(Instant::from_millis(0));
    assert!(
        wake.is_none_or(|t| t > Instant::from_millis(0)),
        "the refused send must not busy-poll (got {wake:?})"
    );
    w.run(3000, 10);
    assert!(w.b.udp_mut(&bh).recv_from_with(|d, _| d.to_vec()).is_err());
    w.a.udp_mut(&uh).send_to(b"late", to).unwrap();
    w.run(3100, 10);
    let got = w.b.udp_mut(&bh).recv_from_with(|d, _| d.to_vec());
    assert_eq!(got.ok(), Some(b"late".to_vec()));
}

/// An Ethernet frame from B to A carrying a UDP datagram from port 9 to
/// `port` with four octets of data.
fn eth_udp6_b_to_a(port: u16) -> Vec<u8> {
    let mut udp = Vec::new();
    udp.extend_from_slice(&9u16.to_be_bytes());
    udp.extend_from_slice(&port.to_be_bytes());
    udp.extend_from_slice(&12u16.to_be_bytes());
    udp.extend_from_slice(&[0, 0, 1, 2, 3, 4]);
    let mut sum: u32 = 0;
    let mut add = |bytes: &[u8]| {
        for pair in bytes.chunks(2) {
            sum += (u32::from(pair[0]) << 8) | u32::from(*pair.get(1).unwrap_or(&0));
        }
    };
    add(&B.to_be_bytes());
    add(&A.to_be_bytes());
    add(&(udp.len() as u32).to_be_bytes());
    add(&[0, 0, 0, 17]);
    add(&udp);
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    udp[6..8].copy_from_slice(&(!(sum as u16)).to_be_bytes());
    let mut f = Vec::new();
    f.extend_from_slice(&[2, 0, 0, 0, 0, 1]);
    f.extend_from_slice(&[2, 0, 0, 0, 0, 2]);
    f.extend_from_slice(&0x86ddu16.to_be_bytes());
    f.extend_from_slice(&[0x60, 0, 0, 0]);
    f.extend_from_slice(&(udp.len() as u16).to_be_bytes());
    f.push(17);
    f.push(64);
    f.extend_from_slice(&B.to_be_bytes());
    f.extend_from_slice(&A.to_be_bytes());
    f.extend_from_slice(&udp);
    if f.len() < 60 {
        f.resize(60, 0);
    }
    f
}

/// While the ICMPv6 errors owed to B fill IP's queue and wait for Neighbor
/// Discovery to resolve B, `poll_at` stays in the future and A sends
/// nothing; once B's Neighbor Advertisement arrives, the errors go out.
#[test]
fn icmpv6_errors_waiting_for_nd_do_not_busy_poll() {
    let mut w = World::new(Medium::Ethernet);
    w.a.poll(Instant::from_millis(0), &mut w.da);
    w.a.poll(Instant::from_millis(1000), &mut w.da);
    w.log.borrow_mut().clear();
    let t = Instant::from_micros(1_100_237);
    for _ in 0..3 {
        w.da.rx.borrow_mut().push_back(eth_udp6_b_to_a(40200));
    }
    w.a.poll(t, &mut w.da);
    assert!(
        w.log.borrow().iter().any(|f| is_ns_from_a_for(f, B)),
        "A asks for B's link address"
    );
    let sent = w.log.borrow().len();
    let at = w.a.poll_at(t);
    assert!(
        at.is_some_and(|x| x > t),
        "poll_at must be in the future, got {at:?} at {t:?}"
    );
    for _ in 0..5 {
        w.a.poll(t, &mut w.da);
        assert_eq!(
            w.log.borrow().len(),
            sent,
            "nothing sent while B is unresolved"
        );
        assert_eq!(w.a.poll_at(t), at, "poll_at stays put");
    }
    let retry = Instant::from_millis(2100);
    assert_eq!(at, Some(retry));
    assert_eq!(w.a.poll_at(Instant::from_millis(1101)), Some(retry));
    let before = Instant::from_micros(retry.total_micros() - 1);
    w.a.poll(before, &mut w.da);
    assert_eq!(w.log.borrow().len(), sent, "no request before {retry:?}");
    w.log.borrow_mut().clear();
    w.a.poll(retry, &mut w.da);
    assert!(
        w.log.borrow().iter().any(|f| is_ns_from_a_for(f, B)),
        "A asks again at {retry:?}"
    );

    let mut na = vec![136, 0, 0, 0, 0x60, 0, 0, 0];
    na.extend_from_slice(&B.to_be_bytes());
    na.extend_from_slice(&[2, 1, 2, 0, 0, 0, 0, 2]);
    let na = eth_icmpv6([2, 0, 0, 0, 0, 1], [2, 0, 0, 0, 0, 2], B, A, na);
    w.log.borrow_mut().clear();
    w.da.rx.borrow_mut().push_back(na);
    w.a.poll(retry, &mut w.da);
    let unreachable = w
        .log
        .borrow()
        .iter()
        .filter(|f| f.len() >= 56 && f[0..6] == [2, 0, 0, 0, 0, 2] && f[20] == 58 && f[54] == 1)
        .count();
    assert!(
        unreachable >= 1,
        "the Destination Unreachable errors go to B"
    );
    assert!(
        w.a.poll_at(retry).is_none_or(|x| x > retry),
        "nothing left to do at once"
    );
}

/// An IPv6 packet of no payload whose Next Header no layer knows, in an
/// unpadded Ethernet frame of 54 octets, as a virtual device sends it. RFC
/// 8200 section 4: "it should discard the packet and send an ICMP Parameter
/// Problem message to the source of the packet, with an ICMP Code value of
/// 1", and Linux 7.2 does. The pointer is the Next Header field, octet 6.
#[test]
fn an_empty_packet_of_an_unknown_next_header_in_a_short_frame_is_answered() {
    let mut w = World::new(Medium::Ethernet);
    w.a.poll(Instant::from_millis(0), &mut w.da);
    w.a.poll(Instant::from_millis(1000), &mut w.da);
    w.log.borrow_mut().clear();
    let t = Instant::from_millis(1100);
    let mut empty = vec![2, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 2, 0x86, 0xdd];
    empty.extend_from_slice(&[0x60, 0, 0, 0, 0, 0, 79, 64]);
    empty.extend_from_slice(&B.to_be_bytes());
    empty.extend_from_slice(&A.to_be_bytes());
    assert_eq!(empty.len(), 54);
    w.da.rx.borrow_mut().push_back(empty);
    w.a.poll(t, &mut w.da);
    let mut na = vec![136, 0, 0, 0, 0x60, 0, 0, 0];
    na.extend_from_slice(&B.to_be_bytes());
    na.extend_from_slice(&[2, 1, 2, 0, 0, 0, 0, 2]);
    let na = eth_icmpv6([2, 0, 0, 0, 0, 1], [2, 0, 0, 0, 0, 2], B, A, na);
    w.da.rx.borrow_mut().push_back(na);
    w.a.poll(t, &mut w.da);
    let answered =
        w.log.borrow().iter().any(|f| {
            f.len() >= 62 && f[20] == 58 && f[54..56] == [4, 1] && f[58..62] == [0, 0, 0, 6]
        });
    assert!(answered, "a Parameter Problem, code 1, at octet 6");
}

/// A Router Advertisement from `router` (link address `mac`) with Router
/// Lifetime `seconds` and no Source Link-Layer Address option, so it makes
/// no Neighbor Cache entry for the router (RFC 4861 section 6.3.4).
fn router_advertisement_from(router: u128, mac: [u8; 6], seconds: u16) -> Vec<u8> {
    let mut ra = vec![134, 0, 0, 0, 64, 0];
    ra.extend_from_slice(&seconds.to_be_bytes());
    ra.extend_from_slice(&[0, 0, 0, 0, 0, 0, 0, 0]);
    let all_nodes: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0001;
    eth_icmpv6([0x33, 0x33, 0, 0, 0, 1], mac, router, all_nodes, ra)
}

#[test]
fn exhausted_neighbour_resolution_reports_the_datagram_before_router_failover() {
    let first = B + 1;
    let second = B + 2;
    let mut w = World::new(Medium::Ethernet);
    w.run(2000, 100);
    for (router, last) in [(first, 3), (second, 4)] {
        w.da.rx.borrow_mut().push_back(router_advertisement_from(
            router,
            [2, 0, 0, 0, 0, last],
            1800,
        ));
    }
    w.settle();
    let remote = v6(0x2001_0db8_0000_0000_0000_0000_0000_0001);
    let socket = w.a.bind_udp(5000, UDP, UdpOptions::new()).unwrap();
    w.a.udp_mut(&socket)
        .send_to(b"first offer", Endpoint::from((remote, 9)))
        .unwrap();
    w.log.borrow_mut().clear();

    w.run(5100, 100);
    assert_eq!(
        w.log
            .borrow()
            .iter()
            .filter(|f| is_ns_from_a_for(f, first))
            .count(),
        3,
        "the first router used all three solicitations"
    );
    let error =
        w.a.udp_mut(&socket)
            .take_error()
            .unwrap()
            .expect("the offer tied to the first router was refused");
    let UdpError::Icmp(error) = error else {
        panic!("not an ICMP error: {error:?}");
    };
    assert_eq!((error.kind, error.code), (1, 3));
    assert!(
        !w.log.borrow().iter().any(|f| is_ns_from_a_for(f, second)),
        "the failed offer was dropped before retrying through the next router"
    );

    w.a.udp_mut(&socket)
        .send_to(b"new offer", Endpoint::from((remote, 9)))
        .unwrap();
    w.settle();
    assert!(w.log.borrow().iter().any(|f| is_ns_from_a_for(f, second)));
}

/// RFC 4861 section 6.3.6: with two routers advertised and neither known
/// reachable or probably reachable, "routers should be selected in a
/// round-robin fashion". Each new off-link destination is a Destination
/// Cache miss; neither router answers its solicitations, so each
/// resolution fails. The second router must be tried, not the first one
/// for every destination.
#[test]
fn routers_not_known_reachable_are_selected_round_robin() {
    let first: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_00f1;
    let second: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_00f2;
    let mut w = World::new(Medium::Ethernet);
    w.run(2000, 100);
    for (router, last) in [(first, 0xf1), (second, 0xf2)] {
        let ra = router_advertisement_from(router, [2, 0, 0, 0, 0, last], 1800);
        w.da.rx.borrow_mut().push_back(ra);
    }
    w.now += 1;
    w.settle();
    let uh = w.a.bind_udp(5000, UDP, UdpOptions::new()).unwrap();
    w.log.borrow_mut().clear();
    for n in 1..=6u128 {
        let far = v6(0x2001_0db8_0000_0000_0000_0000_0000_0000 | n);
        w.a.udp_mut(&uh)
            .send_to(b"far", Endpoint::from((far, 9)))
            .unwrap();
        let until = w.now + 5000;
        w.run(until, 100);
    }
    let log = w.log.borrow();
    let to_first = log.iter().filter(|f| is_ns_from_a_for(f, first)).count();
    let to_second = log.iter().filter(|f| is_ns_from_a_for(f, second)).count();
    assert!(
        to_first > 0 && to_second > 0,
        "both routers are tried: {to_first} solicitations for the first, {to_second} for the second"
    );
}

/// Which of the three polls a test runs.
#[derive(Clone, Copy, Debug)]
enum OnePoll {
    Poll,
    Egress,
    IngressSingle,
}

/// Runs `which` poll on A at `now`; whether it said a socket changed. The
/// single-frame poll is offered a frame for another host, which changes no
/// socket.
fn said_changed(w: &mut World, which: OnePoll, now: Instant) -> bool {
    match which {
        OnePoll::Poll => w.a.poll(now, &mut w.da) == PollResult::SocketStateChanged,
        OnePoll::Egress => w.a.poll_egress(now, &mut w.da) == PollResult::SocketStateChanged,
        OnePoll::IngressSingle => {
            offer_frame_for_another_host(w);
            match w.a.poll_ingress_single(now, &mut w.da) {
                PollIngressSingleResult::SocketStateChanged => true,
                PollIngressSingleResult::PacketProcessed => false,
                PollIngressSingleResult::None => panic!("the offered frame was not taken"),
            }
        }
    }
}

/// An IPv6 packet from B with next header 59 (no next header) to an
/// address that is not A's, in a frame to A's MAC address.
fn offer_frame_for_another_host(w: &mut World) {
    let mut f = vec![2, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 2, 0x86, 0xdd];
    f.extend_from_slice(&[0x60, 0, 0, 0, 0, 0, 59, 64]);
    f.extend_from_slice(&B.to_be_bytes());
    f.extend_from_slice(&(A + 77).to_be_bytes());
    w.da.rx.borrow_mut().push_back(f);
}

/// A neighbour lookup that fails is the waiting UDP socket's error. The
/// poll that writes it says a socket changed, for each of the three polls,
/// and the polls after it, with nothing new, do not.
#[test]
fn the_poll_that_fails_a_lookup_says_its_socket_changed() {
    for which in [OnePoll::Poll, OnePoll::Egress, OnePoll::IngressSingle] {
        let mut w = World::new(Medium::Ethernet);
        w.run(2000, 100);
        let s = w.a.bind_udp(5001, UDP, UdpOptions::new()).unwrap();
        w.a.udp_mut(&s)
            .send_to(&[7; 8], Endpoint::new(v6(B + 9), 9))
            .unwrap();
        let mut said = None;
        for _ in 0..100 {
            w.now += 100;
            let now = Instant::from_millis(w.now);
            let changed = said_changed(&mut w, which, now);
            if w.a.udp_mut(&s).take_error().unwrap().is_some() {
                said = Some(changed);
                break;
            }
            if let OnePoll::IngressSingle = which {
                // The datagram's solicitations go out in an egress poll,
                // which must not be the one that writes the error.
                let _ = w.a.poll_egress(now, &mut w.da);
                assert!(w.a.udp_mut(&s).take_error().unwrap().is_none());
            }
        }
        assert_eq!(said, Some(true), "{which:?}: the poll that wrote the error");
        for _ in 0..5 {
            w.now += 100;
            let now = Instant::from_millis(w.now);
            assert!(
                !said_changed(&mut w, which, now),
                "{which:?}: a later poll with nothing new"
            );
            assert!(w.a.udp_mut(&s).take_error().unwrap().is_none());
        }
    }
}

/// Builds an IPv6 packet from `B` to `A` with Payload Length 0, Next Header 0
/// (Hop-by-Hop Options), and `tail` following the 40-octet fixed header.
fn v6_zero_payload_hbh(tail: &[u8]) -> Vec<u8> {
    let mut p = Vec::with_capacity(40 + tail.len());
    p.extend_from_slice(&[0x60, 0, 0, 0, 0, 0, 0, 64]);
    p.extend_from_slice(&B.to_be_bytes());
    p.extend_from_slice(&A.to_be_bytes());
    p.extend_from_slice(tail);
    p
}

/// Wraps an IPv6 packet in an Ethernet frame from B's MAC to A's MAC.
fn eth_v6_b_to_a(ipv6: &[u8]) -> Vec<u8> {
    let mut f = Vec::with_capacity(14 + ipv6.len());
    f.extend_from_slice(&[2, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 2, 0x86, 0xdd]);
    f.extend_from_slice(ipv6);
    f
}

/// An IPv6 packet with Payload Length 0 and Next Header 0 whose Hop-by-Hop
/// Options header is absent or cut short is discarded silently (both on bare
/// IP and in unpadded 54-octet or padded 60-octet Ethernet frames), while a
/// complete Hop-by-Hop header without a Jumbo Payload option still receives an
/// ICMPv6 Parameter Problem (code 0, pointer 4; RFC 2675 section 3).
#[test]
fn an_ipv6_packet_with_zero_payload_and_absent_or_cut_hop_by_hop_is_dropped_silently() {
    // (a) Medium::Ip, 40B (pl=0, nh=0) -> silent drop.
    {
        let mut w = World::new(Medium::Ip);
        w.a.poll(Instant::from_millis(0), &mut w.da);
        w.log.borrow_mut().clear();
        let pkt = v6_zero_payload_hbh(&[]);
        assert_eq!(pkt.len(), 40);
        w.da.rx.borrow_mut().push_back(pkt);
        w.a.poll(Instant::from_millis(100), &mut w.da);
        assert!(
            w.log.borrow().is_empty(),
            "40B IPv6 (pl=0, nh=0) on Medium::Ip must be dropped silently, got {:?}",
            w.log.borrow().len()
        );
    }

    // (b) Medium::Ethernet, 54B unpadded (pl=0, nh=0) -> silent drop.
    // (c) Medium::Ethernet, 60B padded (pl=0, nh=0, 0x00 and 0xff pad) -> silent drop.
    for (label, tail) in [
        ("54B unpadded Ethernet", Vec::new()),
        ("60B Ethernet 0x00 pad", vec![0x00; 6]),
        ("60B Ethernet 0xff pad", vec![0xff; 6]),
    ] {
        let mut w = World::new(Medium::Ethernet);
        w.a.poll(Instant::from_millis(0), &mut w.da);
        w.a.poll(Instant::from_millis(1000), &mut w.da);
        w.log.borrow_mut().clear();
        let t = Instant::from_millis(1100);
        let frame = eth_v6_b_to_a(&v6_zero_payload_hbh(&tail));
        assert_eq!(frame.len(), 54 + tail.len());
        w.da.rx.borrow_mut().push_back(frame);
        w.a.poll(t, &mut w.da);
        let mut na = vec![136, 0, 0, 0, 0x60, 0, 0, 0];
        na.extend_from_slice(&B.to_be_bytes());
        na.extend_from_slice(&[2, 1, 2, 0, 0, 0, 0, 2]);
        let na = eth_icmpv6([2, 0, 0, 0, 0, 1], [2, 0, 0, 0, 0, 2], B, A, na);
        w.da.rx.borrow_mut().push_back(na);
        w.a.poll(t, &mut w.da);
        assert!(
            w.log.borrow().is_empty(),
            "{label} (pl=0, nh=0) must be dropped silently, got {} frames",
            w.log.borrow().len()
        );
    }

    // (d) Medium::Ip, 48B (pl=0, nh=0, 8B HBH with HdrExtLen=1 needing 16B) -> silent drop.
    {
        let mut w = World::new(Medium::Ip);
        w.a.poll(Instant::from_millis(0), &mut w.da);
        w.log.borrow_mut().clear();
        let pkt = v6_zero_payload_hbh(&[59, 1, 1, 4, 0, 0, 0, 0]);
        assert_eq!(pkt.len(), 48);
        w.da.rx.borrow_mut().push_back(pkt);
        w.a.poll(Instant::from_millis(100), &mut w.da);
        assert!(
            w.log.borrow().is_empty(),
            "48B cut HBH (HdrExtLen=1) on Medium::Ip must be dropped silently, got {}",
            w.log.borrow().len()
        );
    }

    // (e) Control: Medium::Ip, 48B (pl=0, nh=0, complete 8B HBH HdrExtLen=0, PadN(4),
    // no Jumbo Payload option) -> ICMPv6 Parameter Problem (code 0, pointer 4).
    {
        let mut w = World::new(Medium::Ip);
        w.a.poll(Instant::from_millis(0), &mut w.da);
        w.log.borrow_mut().clear();
        let pkt = v6_zero_payload_hbh(&[59, 0, 1, 4, 0, 0, 0, 0]);
        assert_eq!(pkt.len(), 48);
        w.da.rx.borrow_mut().push_back(pkt);
        w.a.poll(Instant::from_millis(100), &mut w.da);
        let answered = w.log.borrow().iter().any(|p| {
            p.len() >= 48 && p[6] == 58 && p[40..42] == [4, 0] && p[44..48] == [0, 0, 0, 4]
        });
        assert!(
            answered,
            "complete 8B HBH without Jumbo Payload option must answer Parameter Problem (0, 4)"
        );
    }
}

#[test]
fn bare_ip_first_poll_answers_ipv6_syn_without_warmup_poll() {
    // Host B has an IPv6 address installed on bare IP and has never been polled.
    // An incoming IPv6 TCP SYN to a closed port must be answered with RST on
    // host B's very first poll, matching IPv4 behavior.
    {
        let mut w = World::new(Medium::Ip);
        w.a.poll(Instant::from_millis(0), &mut w.da);
        let client =
            w.a.connect(Endpoint::new(v6(B), 9999), 40000, TCP, TcpOptions::new())
                .unwrap();
        w.a.poll(Instant::from_millis(0), &mut w.da);
        assert_eq!(w.db.rx.borrow().len(), 1, "host A sent SYN");

        // Host B's first poll receives the SYN and must reply with RST immediately.
        w.b.poll(Instant::from_millis(0), &mut w.db);
        assert!(
            !w.da.rx.borrow().is_empty(),
            "host B must answer IPv6 SYN with RST on its very first poll"
        );
        let reply = w.da.rx.borrow()[0].clone();
        assert!(reply.len() >= 60 && (reply[0] >> 4) == 6 && reply[6] == 6);
        assert_ne!(reply[53] & 0x04, 0, "reply must have TCP RST set");

        w.a.poll(Instant::from_millis(0), &mut w.da);
        assert_eq!(
            w.a.tcp_mut(&client).recv(&mut [0u8; 8]),
            Err(RecvError::Refused)
        );
        w.a.close(client).unwrap();
    }

    // Same setup when host B also bound a UDP socket before its first poll
    // (synchronizing socket config generation before poll 1).
    {
        let mut w = World::new(Medium::Ip);
        let _udp =
            w.b.bind_udp(LocalEndpoint::from(5000), UDP, UdpOptions::new())
                .unwrap();
        w.a.poll(Instant::from_millis(0), &mut w.da);
        let _client =
            w.a.connect(Endpoint::new(v6(B), 9999), 40001, TCP, TcpOptions::new())
                .unwrap();
        w.a.poll(Instant::from_millis(0), &mut w.da);
        assert_eq!(w.db.rx.borrow().len(), 1, "host A sent SYN");

        w.b.poll(Instant::from_millis(0), &mut w.db);
        assert!(
            !w.da.rx.borrow().is_empty(),
            "host B must answer IPv6 SYN with RST on first poll even after bind_udp"
        );
        let reply = w.da.rx.borrow()[0].clone();
        assert!(reply.len() >= 60 && (reply[0] >> 4) == 6 && reply[6] == 6);
        assert_ne!(reply[53] & 0x04, 0, "reply must have TCP RST set");
    }

    // Same setup with a TCP listener on host B: host B answers SYN-ACK on poll 1.
    {
        let mut w = World::new(Medium::Ip);
        let listener = w.b.listen(8080, 1, TCP, TcpOptions::new()).unwrap();
        w.a.poll(Instant::from_millis(0), &mut w.da);
        let _client =
            w.a.connect(Endpoint::new(v6(B), 8080), 40002, TCP, TcpOptions::new())
                .unwrap();
        w.a.poll(Instant::from_millis(0), &mut w.da);
        assert_eq!(w.db.rx.borrow().len(), 1, "host A sent SYN");

        w.b.poll(Instant::from_millis(0), &mut w.db);
        assert!(
            !w.da.rx.borrow().is_empty(),
            "host B listener must answer IPv6 SYN with SYN-ACK on its very first poll"
        );
        let reply = w.da.rx.borrow()[0].clone();
        assert!(reply.len() >= 60 && (reply[0] >> 4) == 6 && reply[6] == 6);
        assert_eq!(reply[53] & 0x12, 0x12, "reply must have TCP SYN+ACK set");
        w.b.close(listener).unwrap();
    }
}

/// On a bare IP link, an IPv6 UDP datagram already waiting on the device at the
/// very first poll after `set_ip_addrs` is delivered immediately, both on
/// initial address assignment and when a new IPv6 address is added later.
#[test]
fn bare_ip_first_poll_delivers_waiting_ipv6_udp_after_set_ip_addrs() {
    let a_addr = v6(0xfd00_0000_0000_0000_0000_0000_0000_0001);
    let b_addr = v6(0xfd00_0000_0000_0000_0000_0000_0000_0002);
    let b_extra = v6(0xfd00_0000_0000_0000_0000_0000_0000_0003);
    let t0 = Instant::from_millis(0);

    let mut w = World::new(Medium::Ip);
    w.a.set_ip_addrs(&[Cidr::new(a_addr, 64).unwrap()]).unwrap();
    w.b.set_ip_addrs(&[Cidr::new(b_addr, 64).unwrap()]).unwrap();

    // Host B has never been polled; bind port 67 and stage one incoming UDP
    // datagram in host B's receive queue before its first poll.
    let tx = w.a.bind_udp(5067, UDP, UdpOptions::new()).unwrap();
    let rx = w.b.bind_udp(67, UDP, UdpOptions::new()).unwrap();
    w.a.udp_mut(&tx)
        .send_to(b"y", Endpoint::new(b_addr, 67))
        .unwrap();
    w.a.poll(t0, &mut w.da);
    assert_eq!(
        w.db.rx.borrow().len(),
        1,
        "one IPv6 UDP frame waits for host B"
    );

    // Host B's very first poll delivers the waiting frame immediately.
    w.b.poll(t0, &mut w.db);
    let mut buf = [0u8; 16];
    let (n, meta) = w.b.udp_mut(&rx).recv_from(&mut buf).unwrap();
    assert_eq!(&buf[..n], b"y");
    assert_eq!(meta.endpoint(), Endpoint::new(a_addr, 5067));

    // Adding a second IPv6 address later also makes it ready for an already
    // waiting frame at the very first poll after `set_ip_addrs`.
    let t1 = Instant::from_millis(100);
    w.b.set_ip_addrs(&[
        Cidr::new(b_addr, 64).unwrap(),
        Cidr::new(b_extra, 64).unwrap(),
    ])
    .unwrap();
    let rx2 = w.b.bind_udp((b_extra, 68), UDP, UdpOptions::new()).unwrap();
    w.a.udp_mut(&tx)
        .send_to(b"z", Endpoint::new(b_extra, 68))
        .unwrap();
    w.a.poll(t1, &mut w.da);
    assert_eq!(
        w.db.rx.borrow().len(),
        1,
        "one IPv6 UDP frame to the new address waits for host B"
    );

    w.b.poll(t1, &mut w.db);
    let (n, meta) = w.b.udp_mut(&rx2).recv_from(&mut buf).unwrap();
    assert_eq!(&buf[..n], b"z");
    assert_eq!(meta.endpoint(), Endpoint::new(a_addr, 5067));

    w.b.close(rx2).unwrap();
    w.b.close(rx).unwrap();
    w.a.close(tx).unwrap();
}

/// On a link without duplicate address detection, a new IPv6 address is held
/// for `bind_udp` from the moment `set_ip_addrs` sets it; on Ethernet, it is
/// refused with `NotLocal` until duplicate address detection completes.
#[test]
fn untested_ipv6_address_is_held_for_bind_udp_immediately_while_dad_waits() {
    // Bare IP (no DAD): immediate bind works before any poll, and a second
    // address added later is also immediately bindable without polling.
    {
        let mut w = World::new(Medium::Ip);
        let ua = w.a.bind_udp((v6(A), 5000), UDP, UdpOptions::new()).unwrap();
        let ub = w.b.bind_udp((v6(B), 5001), UDP, UdpOptions::new()).unwrap();
        w.a.udp_mut(&ua)
            .send_to(b"hi", Endpoint::new(v6(B), 5001))
            .unwrap();
        w.run(20, 10);
        let mut buf = [0u8; 16];
        let (n, meta) = w.b.udp_mut(&ub).recv_from(&mut buf).unwrap();
        assert_eq!(&buf[..n], b"hi");
        assert_eq!(meta.endpoint(), Endpoint::new(v6(A), 5000));

        let extra = v6(0x2001_0db8_0000_0000_0000_0000_0000_0010);
        w.run(5000, 50);
        w.a.set_ip_addrs(&[Cidr::new(v6(A), 64).unwrap(), Cidr::new(extra, 64).unwrap()])
            .unwrap();
        let u2 = w.a.bind_udp((extra, 5002), UDP, UdpOptions::new()).unwrap();
        w.a.close(u2).unwrap();
    }

    // Ethernet (DAD runs): refused while tentative, accepted once DAD finishes.
    {
        let mut w = World::new(Medium::Ethernet);
        assert_eq!(
            w.a.bind_udp((v6(A), 5000), UDP, UdpOptions::new()).err(),
            Some(BindError::NotLocal)
        );
        w.run(5000, 50);
        let ua = w.a.bind_udp((v6(A), 5000), UDP, UdpOptions::new()).unwrap();
        w.a.close(ua).unwrap();
    }
}

/// On a link without duplicate address detection, a new IPv6 address is held
/// for `listen` from the moment `set_ip_addrs` sets it, with no prior poll.
#[test]
fn untested_ipv6_address_is_held_for_listen_immediately() {
    let mut w = World::new(Medium::Ip);
    let mut listener =
        w.b.listen((v6(B), 8080), 1, TCP, TcpOptions::new())
            .unwrap();
    let client =
        w.a.connect(Endpoint::new(v6(B), 8080), 40000, TCP, TcpOptions::new())
            .unwrap();
    w.run(500, 10);
    assert!(w.a.tcp(&client).status().unwrap().may_send);
    let server =
        w.b.accept(&mut listener)
            .unwrap()
            .expect("accepted connection");
    assert!(w.b.tcp(&server).status().unwrap().may_send);
    w.b.close(server).unwrap();
    w.b.close(listener).unwrap();
    w.a.close(client).unwrap();
}

/// On a link without duplicate address detection, a new IPv6 address is held
/// for `connect` and `source_address` from the moment `set_ip_addrs` sets it,
/// with no prior poll.
#[test]
fn untested_ipv6_address_is_held_for_connect_immediately() {
    let mut w = World::new(Medium::Ip);
    assert_eq!(w.a.source_address(v6(B)), Some(v6(A)));
    let mut listener =
        w.b.listen((v6(B), 8081), 1, TCP, TcpOptions::new())
            .unwrap();
    let client =
        w.a.connect(
            Endpoint::new(v6(B), 8081),
            (v6(A), 40001),
            TCP,
            TcpOptions::new(),
        )
        .unwrap();
    w.run(500, 10);
    let server =
        w.b.accept(&mut listener)
            .unwrap()
            .expect("accepted connection");
    assert_eq!(w.a.tcp_mut(&client).send(b"ping").unwrap(), 4);
    w.run(600, 10);
    let mut buf = [0u8; 8];
    let n = w.b.tcp_mut(&server).recv(&mut buf).unwrap();
    assert_eq!(&buf[..n], b"ping");
    w.b.close(server).unwrap();
    w.b.close(listener).unwrap();
    w.a.close(client).unwrap();
}

/// On a link without duplicate address detection, a UDP send naming a new IPv6
/// address succeeds from the moment `set_ip_addrs` sets it; on Ethernet, it is
/// refused with `Unaddressable` until duplicate address detection completes.
#[test]
fn untested_ipv6_address_is_held_for_named_udp_send_immediately_while_dad_waits() {
    // Bare IP (no DAD): immediate named send queues before any poll and arrives
    // from that source address.
    {
        let mut w = World::new(Medium::Ip);
        let ua = w.a.bind_udp(5002, UDP, UdpOptions::new()).unwrap();
        let ub = w.b.bind_udp(5003, UDP, UdpOptions::new()).unwrap();
        let to = UdpMetadata::new(Endpoint::new(v6(B), 5003), Some(v6(A)));
        assert_eq!(w.a.udp_mut(&ua).send_to(b"hello", to), Ok(()));
        w.run(20, 10);
        let mut buf = [0u8; 16];
        let (n, meta) = w.b.udp_mut(&ub).recv_from(&mut buf).unwrap();
        assert_eq!(&buf[..n], b"hello");
        assert_eq!(meta.endpoint(), Endpoint::new(v6(A), 5002));
    }

    // Ethernet (DAD runs): refused while tentative, succeeds once DAD finishes.
    {
        let mut w = World::new(Medium::Ethernet);
        let ua = w.a.bind_udp(5002, UDP, UdpOptions::new()).unwrap();
        let ub = w.b.bind_udp(5003, UDP, UdpOptions::new()).unwrap();
        let to = UdpMetadata::new(Endpoint::new(v6(B), 5003), Some(v6(A)));
        assert_eq!(
            w.a.udp_mut(&ua).send_to(b"hello", to),
            Err(UdpSendError::Unaddressable)
        );
        w.run(5000, 50);
        assert_eq!(w.a.udp_mut(&ua).send_to(b"hello", to), Ok(()));
        w.run(5200, 50);
        let mut buf = [0u8; 16];
        let (n, meta) = w.b.udp_mut(&ub).recv_from(&mut buf).unwrap();
        assert_eq!(&buf[..n], b"hello");
        assert_eq!(meta.endpoint(), Endpoint::new(v6(A), 5002));
    }
}

/// Calling `set_ip_addrs` on Ethernet runs maintenance at time 0 without
/// advancing the clock, emitting frames, shortening a tentative address's
/// duplicate address detection, or disrupting live neighbour and TCP state.
#[test]
fn set_ip_addrs_maintenance_leaves_clock_frames_and_tentative_dad_untouched() {
    let mut w = World::new(Medium::Ethernet);
    w.run(5000, 50);

    // Establish live TCP and neighbour state over A <-> B at t = 5000 ms.
    let mut listener =
        w.b.listen((v6(B), 8082), 1, TCP, TcpOptions::new())
            .unwrap();
    let client =
        w.a.connect(
            Endpoint::new(v6(B), 8082),
            (v6(A), 40002),
            TCP,
            TcpOptions::new(),
        )
        .unwrap();
    let ua = w.a.bind_udp(5004, UDP, UdpOptions::new()).unwrap();
    w.run(5500, 50);
    let server =
        w.b.accept(&mut listener)
            .unwrap()
            .expect("accepted connection");
    assert!(w.a.tcp(&client).status().unwrap().may_send);

    let sent_before = *w.da.sent.borrow();
    let b_rx_before = w.db.rx.borrow().len();

    // Add a second IPv6 address C on host A at t = 5500 ms.
    let extra = v6(0x2001_0db8_0000_0000_0000_0000_0000_0020);
    w.a.set_ip_addrs(&[Cidr::new(v6(A), 64).unwrap(), Cidr::new(extra, 64).unwrap()])
        .unwrap();

    // Zero frames emitted on the wire by set_ip_addrs itself.
    assert_eq!(
        *w.da.sent.borrow(),
        sent_before,
        "set_ip_addrs emitted no frame"
    );
    assert_eq!(w.db.rx.borrow().len(), b_rx_before, "peer rx untouched");

    // DAD probe is still due immediately at the current clock (5500 ms), and
    // passing time 0 clamps up to 5500 ms rather than rewinding the clock.
    assert_eq!(
        w.a.poll_at(Instant::from_millis(5500)),
        Some(Instant::from_millis(5500)),
        "DAD deadline preserved at current clock"
    );
    assert_eq!(
        w.a.poll_at(Instant::ZERO),
        Some(Instant::from_millis(5500)),
        "clock did not rewind to 0"
    );

    // C is still tentative and refused for bind_udp and named UDP send; A
    // remains held.
    assert_eq!(
        w.a.bind_udp((extra, 5005), UDP, UdpOptions::new()).err(),
        Some(BindError::NotLocal)
    );
    assert_eq!(
        w.a.udp_mut(&ua).send_to(
            b"no",
            UdpMetadata::new(Endpoint::new(v6(B), 5004), Some(extra))
        ),
        Err(UdpSendError::Unaddressable)
    );

    // A refused set_ip_addrs leaves addresses, frames, and timers intact.
    assert_eq!(
        w.a.set_ip_addrs(&[Cidr::new(v6(0), 64).unwrap()]),
        Err(AddressRefused)
    );
    assert_eq!(*w.da.sent.borrow(), sent_before);
    assert_eq!(w.a.ip_addrs().len(), 2);

    // Existing TCP connection over A still carries data while C is tentative,
    // and C remains refused partway through DAD (t = 6000 ms).
    assert_eq!(w.a.tcp_mut(&client).send(b"live").unwrap(), 4);
    w.run(6000, 50);
    let mut buf = [0u8; 8];
    let n = w.b.tcp_mut(&server).recv(&mut buf).unwrap();
    assert_eq!(&buf[..n], b"live");
    assert_eq!(
        w.a.bind_udp((extra, 5005), UDP, UdpOptions::new()).err(),
        Some(BindError::NotLocal)
    );

    // After full DAD finishes, C becomes held.
    w.run(9000, 50);
    let u2 = w.a.bind_udp((extra, 5005), UDP, UdpOptions::new()).unwrap();
    w.a.close(u2).unwrap();
    w.b.close(server).unwrap();
    w.b.close(listener).unwrap();
    w.a.close(client).unwrap();
}

/// Builds an IPv6 packet from `B` to `A` carrying an extension header of type
/// `ext_nh` with option bytes `opt_area` (padded in length to a multiple of 8
/// octets: `2 + opt_area.len()` must be a non-zero multiple of 8), followed by
/// a valid UDP datagram from port 5000 to port 5001 with payload `body`.
fn v6_with_options_udp(ext_nh: u8, opt_area: &[u8], body: &[u8]) -> Vec<u8> {
    assert!((2 + opt_area.len()).is_multiple_of(8));
    let hdr_ext_len = ((2 + opt_area.len()) / 8 - 1) as u8;
    let udp_len = (8 + body.len()) as u16;
    let mut udp = Vec::with_capacity(8 + body.len());
    udp.extend_from_slice(&5000u16.to_be_bytes());
    udp.extend_from_slice(&5001u16.to_be_bytes());
    udp.extend_from_slice(&udp_len.to_be_bytes());
    udp.extend_from_slice(&0u16.to_be_bytes());
    udp.extend_from_slice(body);
    let sum = {
        let mut s: u32 = 0;
        let mut add = |bytes: &[u8]| {
            for pair in bytes.chunks(2) {
                let w = (u32::from(pair[0]) << 8) | u32::from(*pair.get(1).unwrap_or(&0));
                s += w;
            }
        };
        add(&B.to_be_bytes());
        add(&A.to_be_bytes());
        add(&(udp.len() as u32).to_be_bytes());
        add(&[0, 0, 0, 17]);
        add(&udp);
        while s > 0xffff {
            s = (s & 0xffff) + (s >> 16);
        }
        !(s as u16)
    };
    let csum = if sum == 0 { 0xffff } else { sum };
    udp[6..8].copy_from_slice(&csum.to_be_bytes());

    let payload_len = (2 + opt_area.len() + udp.len()) as u16;
    let mut p = Vec::with_capacity(40 + usize::from(payload_len));
    p.extend_from_slice(&[0x60, 0, 0, 0]);
    p.extend_from_slice(&payload_len.to_be_bytes());
    p.push(ext_nh);
    p.push(64);
    p.extend_from_slice(&B.to_be_bytes());
    p.extend_from_slice(&A.to_be_bytes());
    p.push(17);
    p.push(hdr_ext_len);
    p.extend_from_slice(opt_area);
    p.extend_from_slice(&udp);
    p
}

/// IPv6 Hop-by-Hop and Destination Options headers carrying more than eight
/// non-padding options, a consecutive padding run over seven octets, or a
/// `PadN` option with nonzero data are silently discarded (no delivery and no
/// ICMPv6 error), while headers within those limits are delivered and an
/// earlier unrecognized option still earns its Parameter Problem.
#[test]
fn ipv6_options_limits_and_padding_are_enforced() {
    // Helper: inject one IPv6 packet on Medium::Ip into node A (bound on UDP 5001)
    // and return (delivered_payload, emitted_packets).
    let run_case = |pkt: Vec<u8>| -> (Option<Vec<u8>>, Vec<Vec<u8>>) {
        let mut w = World::new(Medium::Ip);
        let sock = w.a.bind_udp(5001, UDP, UdpOptions::new()).unwrap();
        w.a.poll(Instant::from_millis(0), &mut w.da);
        w.log.borrow_mut().clear();
        w.da.rx.borrow_mut().push_back(pkt);
        w.a.poll(Instant::from_millis(100), &mut w.da);
        let mut buf = [0u8; 64];
        let delivered = match w.a.udp_mut(&sock).recv_from(&mut buf) {
            Ok((n, _)) => Some(buf[..n].to_vec()),
            Err(UdpRecvError::WouldBlock) => None,
            Err(e) => panic!("unexpected udp error: {e:?}"),
        };
        let emitted = w.log.borrow().iter().cloned().collect();
        (delivered, emitted)
    };

    // Refused: 9 non-padding options (action 00) in Hop-by-Hop and Destination Options.
    let mut nine = Vec::new();
    for _ in 0..9 {
        nine.extend_from_slice(&[0x3e, 0]);
    }
    nine.resize(22, 0);
    for (label, ext_nh) in [("HBH 9 options", 0u8), ("Dest 9 options", 60u8)] {
        let (delivered, emitted) = run_case(v6_with_options_udp(ext_nh, &nine, b"nine"));
        assert!(delivered.is_none(), "{label} must not be delivered");
        assert!(emitted.is_empty(), "{label} must be dropped silently");
    }

    // Refused: >7 consecutive octets of padding (PadN(6)=8, PadN(12)=14, 8xPad1, mixed 2+6=8).
    let padn8 = [1, 6, 0, 0, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0];
    let padn14 = [1, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    let pad1_8 = [0, 0, 0, 0, 0, 0, 0, 0, 0x3e, 4, 0, 0, 0, 0];
    let mixed8 = [0, 0, 1, 4, 0, 0, 0, 0, 0x3e, 4, 0, 0, 0, 0];
    for (label, ext_nh, area) in [
        ("HBH PadN 8 octets", 0u8, &padn8[..]),
        ("Dest PadN 14 octets", 60u8, &padn14[..]),
        ("Dest 8 Pad1 octets", 60u8, &pad1_8[..]),
        ("Dest mixed 8 octets", 60u8, &mixed8[..]),
    ] {
        let (delivered, emitted) = run_case(v6_with_options_udp(ext_nh, area, b"pad"));
        assert!(delivered.is_none(), "{label} must not be delivered");
        assert!(emitted.is_empty(), "{label} must be dropped silently");
    }

    // Refused: PadN with nonzero payload data (within 7 octets).
    let nonzero_padn = [1, 4, 0, 0, 7, 0];
    for (label, ext_nh) in [("HBH nonzero PadN", 0u8), ("Dest nonzero PadN", 60u8)] {
        let (delivered, emitted) = run_case(v6_with_options_udp(ext_nh, &nonzero_padn, b"nz"));
        assert!(delivered.is_none(), "{label} must not be delivered");
        assert!(emitted.is_empty(), "{label} must be dropped silently");
    }

    // Control: 8 non-padding options (action 00) + 6 octets of padding -> delivered.
    let mut eight = Vec::new();
    for _ in 0..8 {
        eight.extend_from_slice(&[0x3e, 0]);
    }
    eight.extend_from_slice(&[1, 4, 0, 0, 0, 0]);
    for (label, ext_nh) in [("HBH 8 options", 0u8), ("Dest 8 options", 60u8)] {
        let (delivered, emitted) = run_case(v6_with_options_udp(ext_nh, &eight, b"ok8"));
        assert_eq!(
            delivered.as_deref(),
            Some(&b"ok8"[..]),
            "{label} must deliver"
        );
        assert!(emitted.is_empty(), "{label} must not emit errors");
    }

    // Control: 7 consecutive octets of padding, then a non-padding option that resets
    // the padding run, then 7 more consecutive octets of padding -> delivered.
    let mut seven_reset_seven = Vec::new();
    seven_reset_seven.extend_from_slice(&[1, 5, 0, 0, 0, 0, 0]); // 7 octets (PadN)
    seven_reset_seven.extend_from_slice(&[0x3e, 0]); // 2 octets (resets padding)
    seven_reset_seven.extend_from_slice(&[0, 0, 0, 0, 0, 0, 0]); // 7 octets (Pad1)
    seven_reset_seven.extend_from_slice(&[0x3e, 4, 0, 0, 0, 0]); // 6 octets -> total 22 (+2=24)
    for (label, ext_nh) in [("HBH 7+opt+7 padding", 0u8), ("Dest 7+opt+7 padding", 60u8)] {
        let (delivered, emitted) =
            run_case(v6_with_options_udp(ext_nh, &seven_reset_seven, b"ok7"));
        assert_eq!(
            delivered.as_deref(),
            Some(&b"ok7"[..]),
            "{label} must deliver"
        );
        assert!(emitted.is_empty(), "{label} must not emit errors");
    }

    // Control: an unrecognized action-11 option before a >7 padding run still
    // reports Parameter Problem (code 2, pointer 42).
    let early_err = [0xc0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    let (delivered, emitted) = run_case(v6_with_options_udp(60, &early_err, b"err"));
    assert!(delivered.is_none());
    assert!(
        emitted.iter().any(|p| {
            p.len() >= 48 && p[6] == 58 && p[40..42] == [4, 2] && p[44..48] == [0, 0, 0, 42]
        }),
        "earlier unrecognized option must still answer Parameter Problem (2, 42)"
    );

    // Reverse order: an unrecognized action-10 (0x80) or action-11 (0xc0) option
    // appearing as the 9th non-padding option hits the option-count limit first
    // and is dropped silently with no delivery and no Parameter Problem.
    for (act_label, ninth_kind) in [("action 10", 0x80u8), ("action 11", 0xc0u8)] {
        let mut nine_unrec = Vec::new();
        for _ in 0..8 {
            nine_unrec.extend_from_slice(&[0x3e, 0]);
        }
        nine_unrec.extend_from_slice(&[ninth_kind, 0]);
        nine_unrec.resize(22, 0);
        for (hdr_label, ext_nh) in [("HBH", 0u8), ("Dest", 60u8)] {
            let (delivered, emitted) = run_case(v6_with_options_udp(ext_nh, &nine_unrec, b"9act"));
            assert!(
                delivered.is_none(),
                "{hdr_label} 9th option ({act_label}) must not be delivered"
            );
            assert!(
                emitted.is_empty(),
                "{hdr_label} 9th option ({act_label}) must be dropped silently with no Parameter Problem"
            );
        }
    }
}

/// RFC 6724 section 5, rule 6: "Prefer matching label", before rule 8 looks at
/// the common prefix. In each row the first source has the destination's label
/// in the RFC's default table, and the second a longer common prefix.
#[test]
fn a_source_with_the_label_of_the_destination_is_chosen() {
    const NATIVE: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0001;
    for (other, destination) in [
        (0x2002 << 112 | 1, 0x2003 << 112 | 1),         // 6to4
        (0x2001_0000 << 96 | 1, 0x2001_0001 << 96 | 1), // Teredo
        (0x3ffe << 112 | 1, 0x3fff << 112 | 1),         // 6bone
        (0xfd00 << 112 | 1, 0xff0e << 112 | 0x99),      // unique local
    ] {
        for own in [[NATIVE, other], [other, NATIVE]] {
            let mut w = World::new(Medium::Ip);
            w.a.set_ip_addrs(&own.map(|a| Cidr::new(v6(a), 64).unwrap()))
                .unwrap();
            assert_eq!(
                w.a.source_address(v6(destination)),
                Some(v6(NATIVE)),
                "{} of {own:x?}",
                v6(destination)
            );
            // The other is still the choice for its own kind.
            assert_eq!(w.a.source_address(v6(other + 1)), Some(v6(other)));
        }
    }
}

/// Both ends dial the same pair, the peer first: its SYN found no
/// connection, and our dial comes before the reset for it left. The dial
/// opens, and the reset leaves before its SYN.
#[test]
fn a_dial_of_the_pair_a_reset_is_owed_for() {
    let t = Instant::from_millis(0);
    let mut w = World::new(Medium::Ip);
    w.a.poll(t, &mut w.da);
    let _far =
        w.a.connect(Endpoint::new(v6(B), 9999), 40000, TCP, TcpOptions::new())
            .unwrap();
    w.a.poll(t, &mut w.da);
    w.b.poll_ingress_single(t, &mut w.db);
    w.log.borrow_mut().clear();
    let _dialed =
        w.b.connect(Endpoint::new(v6(A), 40000), 9999, TCP, TcpOptions::new())
            .unwrap();
    w.b.poll(t, &mut w.db);
    let flags: Vec<u8> = w.log.borrow().iter().map(|packet| packet[53]).collect();
    assert_eq!(flags, [0x14, 0x02], "RST,ACK and SYN");
}

/// Both ends dial the same pair, the peer first: its SYN found no
/// connection, and the reset for it waits until the peer's link address is
/// known. Our dial in that time opens, and the reset leaves before its SYN.
#[test]
fn a_dial_while_the_reset_for_its_pair_waits_for_the_link_address() {
    let mut other = World::new(Medium::Ethernet);
    other.run(2000, 50);
    let _far = other
        .a
        .connect(Endpoint::new(v6(B), 9999), 40000, TCP, TcpOptions::new())
        .unwrap();
    other.settle();
    let syn = other
        .log
        .borrow()
        .iter()
        .find(|f| f[12..14] == [0x86, 0xdd] && f[20] == 6 && f[67] == 2)
        .cloned()
        .expect("the SYN");

    let mut w = World::new(Medium::Ethernet);
    for ms in (0..=2000).step_by(50) {
        w.b.poll(Instant::from_millis(ms), &mut w.db);
    }
    w.log.borrow_mut().clear();
    w.db.rx.borrow_mut().clear();
    w.db.rx.borrow_mut().push_back(syn);
    let now = Instant::from_millis(2010);
    w.b.poll(now, &mut w.db);
    let sent: Vec<(u8, u8)> = w.log.borrow().iter().map(|f| (f[20], f[54])).collect();
    assert_eq!(sent, [(58, 135)], "it asks for the link address first");
    let dialed =
        w.b.connect(Endpoint::new(v6(A), 40000), 9999, TCP, TcpOptions::new());
    assert_eq!(dialed.err(), None);
    // The other end has checked its address when the question comes.
    let asked = w.da.rx.take();
    for ms in (0..=2000).step_by(50) {
        w.a.poll(Instant::from_millis(ms), &mut w.da);
    }
    w.da.rx.replace(asked);
    w.a.poll(now, &mut w.da);
    w.log.borrow_mut().clear();
    w.b.poll(now, &mut w.db);
    let segments: Vec<u8> = (w.log.borrow().iter())
        .filter(|f| f[20] == 6)
        .map(|f| f[67])
        .collect();
    assert_eq!(segments, [0x14, 0x02], "RST,ACK and SYN");
}

/// Whether A may connect to `remote`: the socket is closed again.
fn may_connect(w: &mut World, remote: Endpoint) -> Result<(), ConnectError> {
    let stream =
        w.a.connect(remote, LocalPort::Any, TCP, TcpOptions::new())?;
    w.a.close(stream).unwrap();
    Ok(())
}

/// An IPv6 connect to a remote off the link is refused at the call until a
/// router is known, as Linux's connect fails with `ENETUNREACH`; one to a
/// link-local address is taken.
#[test]
fn a_connect_off_the_link_needs_a_router() {
    let off_link = Endpoint::new(v6(0x2001_0db8_0000_0000_0000_0000_0000_0099), 80);
    let on_link = Endpoint::new(v6(B), 80);
    let mut w = World::new(Medium::Ethernet);
    w.run(2000, 100);
    assert_eq!(may_connect(&mut w, on_link), Ok(()));
    let refused = Err(ConnectError::Unaddressable);
    assert_eq!(may_connect(&mut w, off_link), refused);

    let gateway = Route::new_ipv6_gateway(Ipv6Address::from_bits(B));
    w.a.set_routes(&[gateway]).unwrap();
    assert_eq!(
        may_connect(&mut w, off_link),
        Ok(()),
        "with no poll between"
    );
    w.a.set_routes(&[]).unwrap();
    assert_eq!(may_connect(&mut w, off_link), refused);

    // Router Discovery finds one, whose lifetime is 60 s.
    offer_router_mtu(&mut w, 1500);
    assert_eq!(may_connect(&mut w, off_link), Ok(()));
    w.run(63_000, 1000);
    assert_eq!(may_connect(&mut w, off_link), refused);
}
