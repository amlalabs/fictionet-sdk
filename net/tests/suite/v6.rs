//! Two interfaces with IPv6 addresses on one in-memory link, Ethernet or
//! bare IP: duplicate address detection, neighbour discovery, the TCP
//! handshake, data, and a UDP datagram, through the whole stack; and every
//! frame on the link checked against the rules of RFC 894, RFC 2464 and
//! RFC 4861 it must keep.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::{InterfaceOf, SocketSet, message_arena, reassembly_arena};

/// An interface configured for a 9000-octet link: it uses each device's
/// MTU here, up to 9000.
type Interface = InterfaceOf<{ reassembly_arena(9000) }, { message_arena(9000) }>;
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::{tcp, udp};
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr};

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
        let mut caps = DeviceCapabilities::default();
        caps.medium = self.medium;
        caps.max_transmission_unit = self.mtu;
        caps
    }
}

const A: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0001;
const B: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0002;

fn v6(a: u128) -> IpAddress {
    IpAddress::Ipv6(fictionet_net::wire::Ipv6Address::from_bits(a))
}

fn iface(device: &mut Pipe, last: u8, address: u128) -> Interface {
    let hardware = match device.medium {
        Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last])),
        _ => HardwareAddress::Ip,
    };
    let config = super::config_of(hardware, u64::from(last));
    let mut iface = Interface::new(config, device, Instant::from_millis(0));
    iface.update_ip_addrs(|a| a.push(IpCidr::new(v6(address), 64)).unwrap());
    iface
}

struct World {
    a: Interface,
    b: Interface,
    da: Pipe,
    db: Pipe,
    sa: SocketSet<'static>,
    sb: SocketSet<'static>,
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
        let a = iface(&mut da, 1, A);
        let b = iface(&mut db, 2, B);
        World {
            a,
            b,
            da,
            db,
            sa: SocketSet::new(vec![]),
            sb: SocketSet::new(vec![]),
            log,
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

    /// Runs the world to `until` milliseconds, a poll every `step`.
    fn run(&mut self, until: i64, step: i64) {
        while self.now < until {
            self.now += step;
            self.settle();
        }
    }
}

fn tcp_socket() -> tcp::Socket<'static> {
    let mut s = tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 65535]),
        tcp::SocketBuffer::new(vec![0; 65535]),
    );
    s.set_ack_delay(None);
    s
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
    let mut server = tcp_socket();
    server.listen(80).unwrap();
    let server = w.sb.add(server);
    let mut client = tcp_socket();
    client.connect(w.a.context(), (v6(B), 80), 10000).unwrap();
    let client = w.sa.add(client);
    w.run(3000, 50);
    assert!(
        w.sa.get::<tcp::Socket<'_>>(client).may_send(),
        "the handshake over IPv6"
    );
    assert_eq!(
        w.sb.get::<tcp::Socket<'_>>(server).state(),
        tcp::State::Established
    );
    let mut sink = vec![0; 65535];
    for round in 0..20 {
        w.now += 1;
        let data: Vec<u8> = (0..1000).map(|i| (i + round) as u8).collect();
        assert_eq!(
            w.sa.get_mut::<tcp::Socket<'_>>(client)
                .send_slice(&data)
                .unwrap(),
            1000
        );
        w.settle();
        let n =
            w.sb.get_mut::<tcp::Socket<'_>>(server)
                .recv_slice(&mut sink)
                .unwrap();
        assert_eq!(&sink[..n], &data[..]);
        w.settle();
    }
    let meta = || vec![udp::PacketMetadata::EMPTY; 8];
    let mut u1 = udp::Socket::new(
        udp::PacketBuffer::new(meta(), vec![0; 8192]),
        udp::PacketBuffer::new(meta(), vec![0; 8192]),
    );
    u1.bind(5000).unwrap();
    let mut u2 = udp::Socket::new(
        udp::PacketBuffer::new(meta(), vec![0; 8192]),
        udp::PacketBuffer::new(meta(), vec![0; 8192]),
    );
    u2.bind(5001).unwrap();
    let ua = w.sa.add(u1);
    let ub = w.sb.add(u2);
    w.now += 1;
    w.sa.get_mut::<udp::Socket<'_>>(ua)
        .send_slice(&[9; 4], (v6(B), 5001))
        .unwrap();
    w.settle();
    let (n, meta) =
        w.sb.get_mut::<udp::Socket<'_>>(ub)
            .recv_slice(&mut sink)
            .unwrap();
    assert_eq!(n, 4);
    assert_eq!(meta.endpoint.port, 5000);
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
    let mut client = tcp_socket();
    client.connect(w.a.context(), (v6(B), 80), 10000).unwrap();
    w.sa.add(client);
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
    let mut client = tcp_socket();
    client.connect(w.a.context(), (v6(B), 80), 10000).unwrap();
    w.sa.add(client);

    // Poll strictly when poll_at asks, up to 1000 ms (DAD RetransTimer).
    let mut now_us: i64 = 0;
    let mut steps = 0usize;
    loop {
        let ts = Instant::from_micros(now_us);
        w.a.poll(ts, &mut w.da, &mut w.sa);
        let wake = w.a.poll_at(ts, &w.sa);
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
    let _ = w.a.poll(ts, &mut w.da, &mut w.sa);
    assert_eq!(
        w.a.poll_at(ts, &w.sa),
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
fn eth_icmpv6(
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
    let socket = |port| {
        let buffer = || udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0; 1024]);
        let mut socket = udp::Socket::new(buffer(), buffer());
        socket.bind(port).unwrap();
        socket
    };
    let silent = B + 1;
    let mut waiting = socket(5000);
    waiting.send_slice(b"waiting", (v6(silent), 5002)).unwrap();
    let waiting = w.sa.add(waiting);
    let mut also_waiting = socket(5003);
    also_waiting
        .send_slice(b"also waiting", (v6(silent), 5002))
        .unwrap();
    let also_waiting = w.sa.add(also_waiting);
    let mut unrelated = socket(5001);
    unrelated.send_slice(b"reachable", (v6(B), 5002)).unwrap();
    let unrelated = w.sa.add(unrelated);
    let receiver = w.sb.add(socket(5002));
    w.log.borrow_mut().clear();

    w.settle();
    assert!(
        w.sa.get_mut::<udp::Socket<'_>>(waiting)
            .take_icmp_error()
            .is_none()
    );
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
    let (data, _) = w.sb.get_mut::<udp::Socket<'_>>(receiver).recv().unwrap();
    assert_eq!(data, b"reachable");
    assert!(
        w.sa.get_mut::<udp::Socket<'_>>(unrelated)
            .take_icmp_error()
            .is_none()
    );
    for handle in [waiting, also_waiting] {
        let socket = w.sa.get_mut::<udp::Socket<'_>>(handle);
        let error = socket
            .take_icmp_error()
            .expect("each waiting datagram gets an ICMPv6 error");
        assert_eq!((error.kind, error.code), (1, 3));
        assert!(socket.take_icmp_error().is_none());
    }
}

#[test]
fn exhausted_neighbour_resolution_reports_a_soft_tcp_error() {
    let mut w = World::new(Medium::Ethernet);
    w.run(2000, 100);
    let silent = B + 1;
    let mut client = tcp_socket();
    client
        .connect(w.a.context(), (v6(silent), 80), 49152)
        .unwrap();
    let client = w.sa.add(client);
    w.log.borrow_mut().clear();

    w.settle();
    assert!(
        w.sa.get_mut::<tcp::Socket<'_>>(client)
            .take_icmp_error()
            .is_none()
    );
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
    let client = w.sa.get_mut::<tcp::Socket<'_>>(client);
    assert_eq!(client.state(), tcp::State::SynSent);
    let error = client
        .take_icmp_error()
        .expect("TCP gets a soft ICMPv6 error");
    assert_eq!((error.kind, error.code), (1, 3));
}

#[test]
fn same_ms_sync6_unblocks_deferred_tcp_and_udp_sockets() {
    // 1. TCP deferred at t=0 during DAD: at t=1000 ms, drain_link completes DAD,
    //    sync6() -> sync_sockets_slow() -> link_resolved_cold() updates ip.host.v6
    //    and unblocks TCP immediately inside the same poll(1000 ms).
    let mut w_tcp = World::new(Medium::Ethernet);
    let mut client = tcp_socket();
    client
        .connect(w_tcp.a.context(), (v6(B), 80), 10000)
        .unwrap();
    w_tcp.sa.add(client);
    w_tcp
        .a
        .poll(Instant::from_millis(0), &mut w_tcp.da, &mut w_tcp.sa);
    w_tcp.log.borrow_mut().clear();
    w_tcp
        .a
        .poll(Instant::from_millis(1000), &mut w_tcp.da, &mut w_tcp.sa);
    assert!(
        w_tcp.log.borrow().iter().any(|f| is_ns_from_a_for(f, B)),
        "TCP deferred during DAD must wake at t=1000 ms when sync6() succeeds"
    );

    // 2. UDP queued right before DAD completes at t=1000 ms: drain_link finishes
    //    DAD and sync6() -> sync_sockets_slow() must update sockets.udp.source6
    //    BEFORE UDP TX runs in the same poll(1000 ms) so the datagram is not
    //    refused with source6 == 0, and immediately emits an NS for B.
    let mut w_udp = World::new(Medium::Ethernet);
    let meta = || vec![udp::PacketMetadata::EMPTY; 4];
    let mut u = udp::Socket::new(
        udp::PacketBuffer::new(meta(), vec![0; 1024]),
        udp::PacketBuffer::new(meta(), vec![0; 1024]),
    );
    u.bind(5000).unwrap();
    let uh = w_udp.sa.add(u);
    w_udp
        .a
        .poll(Instant::from_millis(0), &mut w_udp.da, &mut w_udp.sa);
    w_udp.log.borrow_mut().clear();
    w_udp
        .sa
        .get_mut::<udp::Socket<'_>>(uh)
        .send_slice(b"hi", (v6(B), 5001))
        .unwrap();
    w_udp
        .a
        .poll(Instant::from_millis(1000), &mut w_udp.da, &mut w_udp.sa);
    assert!(
        w_udp.log.borrow().iter().any(|f| is_ns_from_a_for(f, B)),
        "UDP queued at t=1000 ms must see updated source6 from sync6() in the same poll"
    );
}

#[test]
fn split_poll_ingress_ra_and_maintenance_dad_wake_deferred_v6_socket() {
    // Part 1: poll_maintenance(1000 ms) finishes DAD and runs sync6() (bumping
    // config_gen); poll_egress(1000 ms) at the exact same timestamp must wake
    // the deferred socket via sync_sockets_slow -> link_resolved_cold.
    let mut w = World::new(Medium::Ethernet);
    let mut client = tcp_socket();
    client.connect(w.a.context(), (v6(B), 80), 10001).unwrap();
    w.sa.add(client);
    w.a.poll(Instant::from_millis(0), &mut w.da, &mut w.sa);
    w.log.borrow_mut().clear();
    w.a.poll_maintenance(Instant::from_millis(1000));
    w.a.poll_egress(Instant::from_millis(1000), &mut w.da, &mut w.sa);
    assert!(
        w.log.borrow().iter().any(|f| is_ns_from_a_for(f, B)),
        "poll_maintenance(1000) + poll_egress(1000) must wake deferred IPv6 socket"
    );

    // Part 2: at t=1500 ms, a UDP datagram to on-link router fe80::ff is
    // deferred at deferred_at=1500 (unresolved MAC). A Router Advertisement
    // from fe80::ff with SLLA arrives in poll_ingress_single at the EXACT SAME
    // timestamp (1500 ms), invoking sync6() -> link_resolved_cold() and setting
    // default router gateway6 (bumping config_gen). poll_egress at the exact
    // same timestamp must immediately transmit BOTH the previously deferred
    // datagram to fe80::ff AND a new off-link datagram to 2001:db8::99!
    let mut w2 = World::new(Medium::Ethernet);
    w2.a.poll(Instant::from_millis(0), &mut w2.da, &mut w2.sa);
    w2.a.poll(Instant::from_millis(1000), &mut w2.da, &mut w2.sa);
    let meta = || vec![udp::PacketMetadata::EMPTY; 4];
    let mut u = udp::Socket::new(
        udp::PacketBuffer::new(meta(), vec![0; 1024]),
        udp::PacketBuffer::new(meta(), vec![0; 1024]),
    );
    u.bind(5000).unwrap();
    let router_ip: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_00ff;
    let router_mac = [2, 0, 0, 0, 0, 0xff];
    let off_link = v6(0x2001_0db8_0000_0000_0000_0000_0000_0099);
    u.send_slice(b"onlink", (v6(router_ip), 5001)).unwrap();
    let uh = w2.sa.add(u);
    let t = Instant::from_millis(1500);
    w2.a.poll_egress(t, &mut w2.da, &mut w2.sa);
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
    w2.a.poll_ingress_single(t, &mut w2.da, &mut w2.sa);
    // Also enqueue an off-link datagram that depends on the RA's default router.
    w2.sa
        .get_mut::<udp::Socket<'_>>(uh)
        .send_slice(b"ra!", (off_link, 5001))
        .unwrap();
    w2.a.poll_egress(t, &mut w2.da, &mut w2.sa);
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
    w.a.poll(Instant::from_millis(0), &mut w.da, &mut w.sa);
    w.a.poll(Instant::from_millis(1000), &mut w.da, &mut w.sa);
    let meta = || vec![udp::PacketMetadata::EMPTY; 4];
    let mut u = udp::Socket::new(
        udp::PacketBuffer::new(meta(), vec![0; 1024]),
        udp::PacketBuffer::new(meta(), vec![0; 1024]),
    );
    u.bind(5000).unwrap();
    let uh = w.sa.add(u);

    // Pre-populate A's Neighbor Cache for B (02:00:00:00:00:02) via an NS with SLLA.
    let mut ns_b = vec![135, 0, 0, 0, 0, 0, 0, 0];
    ns_b.extend_from_slice(&A.to_be_bytes());
    ns_b.extend_from_slice(&[1, 1, 2, 0, 0, 0, 0, 2]); // SLLA = B's MAC
    let ns_b_frame = eth_icmpv6([2, 0, 0, 0, 0, 1], [2, 0, 0, 0, 0, 2], B, A, ns_b);
    w.da.rx.borrow_mut().push_back(ns_b_frame);
    w.a.poll(Instant::from_millis(1100), &mut w.da, &mut w.sa);

    // Now inject a unicast NS from unknown peer C (fe80::99) with NO SLLA option.
    // The link starts no resolution for a peer's solicitation and owes C no
    // answer.
    let c_ip: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0099;
    let mut ns_c = vec![135, 0, 0, 0, 0, 0, 0, 0];
    ns_c.extend_from_slice(&A.to_be_bytes());
    let ns_c_frame = eth_icmpv6([2, 0, 0, 0, 0, 1], [2, 0, 0, 0, 0, 0x99], c_ip, A, ns_c);
    w.da.rx.borrow_mut().push_back(ns_c_frame);
    w.a.poll(Instant::from_millis(1200), &mut w.da, &mut w.sa);
    w.log.borrow_mut().clear();

    // Send a UDP datagram to resolved peer B: egress goes.
    w.sa.get_mut::<udp::Socket<'_>>(uh)
        .send_slice(b"live", (v6(B), 5001))
        .unwrap();
    w.a.poll(Instant::from_millis(1200), &mut w.da, &mut w.sa);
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
    let mut client = tcp_socket();
    client
        .connect(w.a.context(), (v6(B), 80), (v6(A), 10005))
        .unwrap();
    w.sa.add(client);

    // t = 0: A is tentative, so TCP SYN triggers ip.want(0) -> want_wake = 1000 ms.
    w.a.poll(Instant::from_millis(0), &mut w.da, &mut w.sa);
    // t = 1000: DAD finishes AND want_wake (1000 ms) is due.
    let t1000 = Instant::from_millis(1000);
    w.a.poll(t1000, &mut w.da, &mut w.sa);
    let wake = w.a.poll_at(t1000, &w.sa);
    assert!(
        wake.is_none_or(|t| t > t1000),
        "Item 25: expired ip.host.want_wake must drain inside poll(1000) without busy-polling (got {wake:?})"
    );
}

#[test]
fn ipv6_tcp_bulk_transfer_can_use_the_device_mtu() {
    for (medium, frame_mtu, ip_mtu) in [(Medium::Ethernet, 1514, 1500), (Medium::Ip, 9000, 9000)] {
        let mut w = World::with_mtu(medium, frame_mtu);
        let mut server = tcp_socket();
        server.listen(80).unwrap();
        let server = w.sb.add(server);
        let mut client = tcp_socket();
        client.connect(w.a.context(), (v6(B), 80), 10006).unwrap();
        let client = w.sa.add(client);
        w.run(3000, 50);
        assert_eq!(
            w.sb.get::<tcp::Socket<'_>>(server).state(),
            tcp::State::Established
        );

        let payload: Vec<u8> = (0..10_000usize).map(|i| (i & 0xff) as u8).collect();
        let mut sent = 0usize;
        let mut received = Vec::with_capacity(payload.len());
        let mut buf = [0u8; 4096];
        for _ in 0..200 {
            if sent < payload.len() {
                let n =
                    w.sa.get_mut::<tcp::Socket<'_>>(client)
                        .send_slice(&payload[sent..])
                        .unwrap();
                sent += n;
            }
            w.now += 5;
            w.settle();
            while let Ok(n) = w.sb.get_mut::<tcp::Socket<'_>>(server).recv_slice(&mut buf) {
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

#[test]
fn a_router_advertisement_s_mtu_is_used() {
    // RFC 4861 6.3.4: "hosts SHOULD copy the option's value into LinkMTU".
    // After an advertisement with an MTU option of 1280, no IPv6 packet over
    // 1280 octets leaves, and a small one still goes.
    let mut w = World::new(Medium::Ethernet);
    w.run(2000, 100);
    offer_router_mtu(&mut w, 1280);
    let meta = || vec![udp::PacketMetadata::EMPTY; 4];
    let mut u1 = udp::Socket::new(
        udp::PacketBuffer::new(meta(), vec![0; 4096]),
        udp::PacketBuffer::new(meta(), vec![0; 4096]),
    );
    u1.bind(5000).unwrap();
    let mut u2 = udp::Socket::new(
        udp::PacketBuffer::new(meta(), vec![0; 4096]),
        udp::PacketBuffer::new(meta(), vec![0; 4096]),
    );
    u2.bind(5001).unwrap();
    let ua = w.sa.add(u1);
    w.sb.add(u2);
    w.log.borrow_mut().clear();
    let _ =
        w.sa.get_mut::<udp::Socket<'_>>(ua)
            .send_slice(&[7; 1300], (v6(B), 5001));
    w.now += 1;
    w.settle();
    w.sa.get_mut::<udp::Socket<'_>>(ua)
        .send_slice(&[8; 4], (v6(B), 5001))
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
        let mut w = World::with_mtu(Medium::Ethernet, 1279 + 14);
        w.a.set_any_ip(bind_address.is_some());
        let buffer = || udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 1], vec![0; 1024]);
        let mut socket = udp::Socket::new(buffer(), buffer());
        match bind_address {
            Some(address) => socket.bind((address, 5000)).unwrap(),
            None => socket.bind(5000).unwrap(),
        }
        let handle = w.sa.add(socket);
        let socket = w.sa.get_mut::<udp::Socket<'_>>(handle);
        socket.send_slice(b"small", (v6(B), 5001)).unwrap();
        assert!(!socket.can_send());

        w.settle();
        assert!(w.sa.get::<udp::Socket<'_>>(handle).can_send());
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

#[test]
fn udp_queued_while_the_address_is_tentative_goes_once_it_is_assigned() {
    // A datagram queued during the duplicate address test (RFC 4862 5.4:
    // a tentative address is not used as a source) waits for the test to
    // end and then goes: send accepted it, so it is not lost.
    let mut w = World::new(Medium::Ethernet);
    let meta = || vec![udp::PacketMetadata::EMPTY; 4];
    let mut u = udp::Socket::new(
        udp::PacketBuffer::new(meta(), vec![0; 1024]),
        udp::PacketBuffer::new(meta(), vec![0; 1024]),
    );
    u.bind(5000).unwrap();
    let uh = w.sa.add(u);
    w.a.poll(Instant::from_millis(0), &mut w.da, &mut w.sa);
    w.sa.get_mut::<udp::Socket<'_>>(uh)
        .send_slice(b"early", (v6(B), 5001))
        .unwrap();
    w.a.poll(Instant::from_millis(0), &mut w.da, &mut w.sa);
    let wake = w.a.poll_at(Instant::from_millis(0), &w.sa);
    assert!(
        wake.is_none_or(|t| t > Instant::from_millis(0)),
        "a datagram waiting for its source must not busy-poll (got {wake:?})"
    );
    let mut sb_udp = udp::Socket::new(
        udp::PacketBuffer::new(meta(), vec![0; 1024]),
        udp::PacketBuffer::new(meta(), vec![0; 1024]),
    );
    sb_udp.bind(5001).unwrap();
    let bh = w.sb.add(sb_udp);
    w.run(3000, 10);
    let got =
        w.sb.get_mut::<udp::Socket<'_>>(bh)
            .recv()
            .map(|(d, _)| d.to_vec());
    assert_eq!(
        got.ok(),
        Some(b"early".to_vec()),
        "a datagram queued while the source was tentative must be sent once DAD ends"
    );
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
    w.a.poll(Instant::from_millis(0), &mut w.da, &mut w.sa);
    w.a.poll(Instant::from_millis(1000), &mut w.da, &mut w.sa);
    w.log.borrow_mut().clear();
    let t = Instant::from_millis(1100);
    for _ in 0..3 {
        w.da.rx.borrow_mut().push_back(eth_udp6_b_to_a(40200));
    }
    w.a.poll(t, &mut w.da, &mut w.sa);
    assert!(
        w.log.borrow().iter().any(|f| is_ns_from_a_for(f, B)),
        "A asks for B's link address"
    );
    let sent = w.log.borrow().len();
    let at = w.a.poll_at(t, &w.sa);
    assert!(
        at.is_some_and(|x| x > t),
        "poll_at must be in the future, got {at:?} at {t:?}"
    );
    for _ in 0..5 {
        w.a.poll(t, &mut w.da, &mut w.sa);
        assert_eq!(
            w.log.borrow().len(),
            sent,
            "nothing sent while B is unresolved"
        );
        assert_eq!(w.a.poll_at(t, &w.sa), at, "poll_at stays put");
    }
    let mut na = vec![136, 0, 0, 0, 0x60, 0, 0, 0];
    na.extend_from_slice(&B.to_be_bytes());
    na.extend_from_slice(&[2, 1, 2, 0, 0, 0, 0, 2]);
    let na = eth_icmpv6([2, 0, 0, 0, 0, 1], [2, 0, 0, 0, 0, 2], B, A, na);
    w.log.borrow_mut().clear();
    w.da.rx.borrow_mut().push_back(na);
    w.a.poll(t, &mut w.da, &mut w.sa);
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
        w.a.poll_at(t, &w.sa).is_none_or(|x| x > t),
        "nothing left to do at once"
    );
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
    let buffer = || udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0; 1024]);
    let mut socket = udp::Socket::new(buffer(), buffer());
    socket.bind(5000).unwrap();
    let remote = v6(0x2001_0db8_0000_0000_0000_0000_0000_0001);
    socket.send_slice(b"first offer", (remote, 9)).unwrap();
    let socket = w.sa.add(socket);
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
        w.sa.get_mut::<udp::Socket<'_>>(socket)
            .take_icmp_error()
            .expect("the offer tied to the first router was refused");
    assert_eq!((error.kind, error.code), (1, 3));
    assert!(
        !w.log.borrow().iter().any(|f| is_ns_from_a_for(f, second)),
        "the failed offer was dropped before retrying through the next router"
    );

    w.sa.get_mut::<udp::Socket<'_>>(socket)
        .send_slice(b"new offer", (remote, 9))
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
    let meta = || vec![udp::PacketMetadata::EMPTY; 8];
    let mut u = udp::Socket::new(
        udp::PacketBuffer::new(meta(), vec![0; 1024]),
        udp::PacketBuffer::new(meta(), vec![0; 1024]),
    );
    u.bind(5000).unwrap();
    let uh = w.sa.add(u);
    w.log.borrow_mut().clear();
    for n in 1..=6u128 {
        let far = v6(0x2001_0db8_0000_0000_0000_0000_0000_0000 | n);
        w.sa.get_mut::<udp::Socket<'_>>(uh)
            .send_slice(b"far", (far, 9))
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
