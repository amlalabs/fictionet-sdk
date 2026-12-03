//! `#![no_std]`, zero-heap unit tests for `fictionet-net`: fixed-slice
//! `SocketSet`, `FixedLoopback`, bounded polling, facade helpers, wire
//! exports, TCP timestamp toggle, and `core::task::Waker` registration.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::iface::{
    Config, Interface, PollIngressSingleResult, PollResult, SocketSet, SocketStorage,
};
use crate::phy::{FixedLoopback, Medium};
#[cfg(feature = "socket-dhcpv4")]
use crate::socket::dhcpv4;
#[cfg(feature = "socket-dns")]
use crate::socket::dns;
use crate::socket::{Socket, tcp, udp};
use crate::time::{Duration, Instant};
#[cfg(feature = "socket-dns")]
use crate::wire::DnsQueryType;
use crate::wire::{
    EthernetAddress, EthernetProtocol, HardwareAddress, IpAddress, IpCidr, IpProtocol, IpVersion,
    Ipv4Address, Ipv4Cidr, Ipv6Address, Ipv6Cidr,
};

#[test]
fn interface_uses_configured_inline_table_limits() {
    let mut config = Config::for_test(HardwareAddress::Ip, 0);
    let limits = config.default_ip_limits(1500);
    config.ip_limits = Some(crate::iface::IpLimits {
        addresses4: 2,
        multicast_groups: (1, 0),
        ..limits
    });
    config.link_limits.addresses = 1;
    let mut device = FixedLoopback::<4, 1500>::new(Medium::Ip);
    let mut iface = Interface::new(config, &mut device, Instant::ZERO);
    iface.update_ip_addrs(|addresses| {
        let local = IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24);
        let overflow = IpCidr::new(IpAddress::v4(10, 0, 0, 2), 24);
        assert_eq!(addresses.push(local), Ok(()));
        assert_eq!(addresses.push(overflow), Err(overflow));
    });
    assert!(iface.join_multicast_group(IpAddress::v4(239, 1, 0, 1)));
    assert!(!iface.join_multicast_group(IpAddress::v4(239, 1, 0, 2)));
}

#[test]
fn a_deferred_datagram_retries_at_the_link_failure_time() {
    use fictionet_stack::UdpEthStep;

    let mut device = FixedLoopback::<16, 1514>::new(Medium::Ethernet);
    let mut iface = Interface::new(
        Config::for_test(
            HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, 1])),
            1,
        ),
        &mut device,
        Instant::ZERO,
    );
    iface.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24))
            .unwrap();
    });
    iface.poll_maintenance(Instant::ZERO);

    let mut rx_meta = [udp::PacketMetadata::EMPTY; 2];
    let mut rx = [0; 128];
    let mut tx_meta = [udp::PacketMetadata::EMPTY; 2];
    let mut tx = [0; 128];
    let mut sender = udp::Socket::new(
        udp::PacketBuffer::new(&mut rx_meta[..], &mut rx[..]),
        udp::PacketBuffer::new(&mut tx_meta[..], &mut tx[..]),
    );
    sender.bind(5000).unwrap();
    let mut storage = [SocketStorage::EMPTY];
    let mut sockets = SocketSet::new(&mut storage[..]);
    let handle = sockets.add(sender);
    iface.sync_sockets_slow(&mut sockets);
    sockets
        .get_mut::<udp::Socket<'_>>(handle)
        .send_slice(b"queued", (IpAddress::v4(10, 0, 0, 9), 6000))
        .unwrap();

    let slice = &mut sockets.tcp.rows.storage.as_mut()[..1];
    let mut udp = sockets.udp.make_tx_view::<false, true>(
        slice,
        &mut sockets.kept[..],
        &sockets.udp_addresses,
        0,
    );
    assert!(matches!(
        iface.stack.prepare_udp_eth(&mut udp),
        UdpEthStep::DrainLink
    ));
    let mut frame = [0; 1514];
    for now in [0, 1000, 2000] {
        let _ = iface.stack.advance_clock(now);
        while let Some(plan) = iface.stack.prepare_link() {
            iface.stack.emit_link(&plan, &mut frame);
        }
    }

    let _ = iface.stack.advance_clock(3000);
    assert!(matches!(
        iface.stack.prepare_udp_eth(&mut udp),
        UdpEthStep::DrainLink
    ));
    assert_eq!(udp.deferred_at, 3000);
    while let Some(plan) = iface.stack.prepare_link() {
        iface.stack.emit_link(&plan, &mut frame);
    }
    assert!(matches!(
        iface.stack.prepare_udp_eth(&mut udp),
        UdpEthStep::Retry
    ));
    assert_eq!(iface.stack.last_now(), 3000);
    sockets.udp.save_tx_view(&udp);
    assert_eq!(sockets.get::<udp::Socket<'_>>(handle).send_queue(), 0);
}

#[test]
fn nostd_tcp_and_udp_over_fixed_slice_and_loopback() {
    let mut device = FixedLoopback::<16, 1500>::new(Medium::Ip);
    let mut iface = Interface::new(
        Config::for_test(HardwareAddress::Ip, 0),
        &mut device,
        Instant::ZERO,
    );
    iface.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24))
            .unwrap();
    });

    let mut storage = [
        SocketStorage::EMPTY,
        SocketStorage::EMPTY,
        SocketStorage::EMPTY,
        SocketStorage::EMPTY,
    ];
    let mut sockets = SocketSet::new(&mut storage[..]);

    let mut s_rx = [0u8; 512];
    let mut s_tx = [0u8; 512];
    let mut c_rx = [0u8; 512];
    let mut c_tx = [0u8; 512];
    let mut runs1 = [tcp::Run::EMPTY; 12];
    let mut server = tcp_socket(&mut s_rx[..], &mut s_tx[..], &mut runs1);
    server.set_ack_delay(None);
    server.listen(8080).unwrap();

    let mut runs2 = [tcp::Run::EMPTY; 12];
    let mut client = tcp_socket(&mut c_rx[..], &mut c_tx[..], &mut runs2);
    client.set_ack_delay(None);
    client
        .connect(iface.context(), (IpAddress::v4(10, 0, 0, 1), 8080), 40000)
        .unwrap();

    let mut u1_rm = [udp::PacketMetadata::EMPTY; 2];
    let mut u1_rp = [0u8; 128];
    let mut u1_tm = [udp::PacketMetadata::EMPTY; 2];
    let mut u1_tp = [0u8; 128];
    let mut u1 = udp::Socket::new(
        udp::PacketBuffer::new(&mut u1_rm[..], &mut u1_rp[..]),
        udp::PacketBuffer::new(&mut u1_tm[..], &mut u1_tp[..]),
    );
    u1.bind(5000).unwrap();

    let mut u2_rm = [udp::PacketMetadata::EMPTY; 2];
    let mut u2_rp = [0u8; 128];
    let mut u2_tm = [udp::PacketMetadata::EMPTY; 2];
    let mut u2_tp = [0u8; 128];
    let mut u2 = udp::Socket::new(
        udp::PacketBuffer::new(&mut u2_rm[..], &mut u2_rp[..]),
        udp::PacketBuffer::new(&mut u2_tm[..], &mut u2_tp[..]),
    );
    u2.bind(5001).unwrap();

    let sh = sockets.add(server);
    let ch = sockets.add(client);
    let u1h = sockets.add(u1);
    let u2h = sockets.add(u2);

    // Complete TCP 3-way handshake using bounded poll steps.
    let mut now = Instant::from_millis(10);
    for _ in 0..8 {
        iface.poll_maintenance(now);
        let _ = iface.poll_egress(now, &mut device, &mut sockets);
        while iface.poll_ingress_single(now, &mut device, &mut sockets)
            != PollIngressSingleResult::None
        {}
        now += Duration::from_millis(1);
    }

    assert_eq!(
        sockets.get::<tcp::Socket<'_>>(ch).state(),
        tcp::State::Established
    );
    assert_eq!(
        sockets.get::<tcp::Socket<'_>>(sh).state(),
        tcp::State::Established
    );

    // TCP echo
    assert_eq!(
        sockets
            .get_mut::<tcp::Socket<'_>>(ch)
            .send_slice(b"hello no_std")
            .unwrap(),
        12
    );
    for _ in 0..4 {
        let _ = iface.poll(now, &mut device, &mut sockets);
        now += Duration::from_millis(1);
    }
    let mut buf = [0u8; 32];
    let n = sockets
        .get_mut::<tcp::Socket<'_>>(sh)
        .recv_slice(&mut buf)
        .unwrap();
    assert_eq!(&buf[..n], b"hello no_std");

    // UDP datagram
    sockets
        .get_mut::<udp::Socket<'_>>(u1h)
        .send_slice(b"ping", (IpAddress::v4(10, 0, 0, 1), 5001))
        .unwrap();
    assert_eq!(
        iface.poll_egress(now, &mut device, &mut sockets),
        PollResult::SocketStateChanged
    );
    assert_eq!(
        iface.poll_ingress_single(now, &mut device, &mut sockets),
        PollIngressSingleResult::SocketStateChanged
    );
    assert_eq!(
        iface.poll_ingress_single(now, &mut device, &mut sockets),
        PollIngressSingleResult::None
    );
    let (un, meta) = sockets
        .get_mut::<udp::Socket<'_>>(u2h)
        .recv_slice(&mut buf)
        .unwrap();
    assert_eq!(&buf[..un], b"ping");
    assert_eq!(meta.endpoint.port, 5000);
}

#[test]
#[should_panic(expected = "adding a socket to a full SocketSet")]
fn nostd_socket_set_fixed_slice_panics_when_full() {
    let mut storage = [SocketStorage::EMPTY; 1];
    let mut sockets = SocketSet::new(&mut storage[..]);

    let mut rx1 = [0u8; 16];
    let mut tx1 = [0u8; 16];
    let mut rx2 = [0u8; 16];
    let mut tx2 = [0u8; 16];
    let mut runs3 = [tcp::Run::EMPTY; 12];
    let _ = sockets.add(tcp_socket(&mut rx1[..], &mut tx1[..], &mut runs3));
    let mut runs4 = [tcp::Run::EMPTY; 12];
    let _ = sockets.add(tcp_socket(&mut rx2[..], &mut tx2[..], &mut runs4));
}

#[test]
fn facade_helpers_and_wire_exports() {
    let mut device = FixedLoopback::<4, 1514>::new(Medium::Ethernet);
    let mac1 = EthernetAddress([0x02, 0x00, 0x00, 0x00, 0x00, 0x01]);
    let mac2 = EthernetAddress([0x02, 0x00, 0x00, 0x00, 0x00, 0x02]);
    let mut iface = Interface::new(
        Config::for_test(HardwareAddress::Ethernet(mac1), 0),
        &mut device,
        Instant::ZERO,
    );
    assert_eq!(iface.hardware_addr(), HardwareAddress::Ethernet(mac1));
    iface.set_hardware_addr(HardwareAddress::Ethernet(mac2));
    assert_eq!(iface.hardware_addr(), HardwareAddress::Ethernet(mac2));

    // Reassembly timeout default (60s) and mutation.
    assert_eq!(iface.reassembly_timeout(), Duration::from_secs(30));
    iface.set_reassembly_timeout(Duration::from_secs(60));
    assert_eq!(iface.reassembly_timeout(), Duration::from_secs(60));

    // IPv4 & IPv6 addresses and source selection.
    let v4_a = Ipv4Address::new(10, 0, 1, 10);
    let v4_b = Ipv4Address::new(192, 168, 5, 10);
    let v6_ll = Ipv6Address::new(0xfe80, 0, 0, 0, 0, 0, 0, 1);
    let v6_g1 = Ipv6Address::new(0x2001, 0xdb8, 1, 0, 0, 0, 0, 1);
    let v6_g2 = Ipv6Address::new(0x2001, 0xdb8, 2, 0, 0, 0, 0, 1);
    iface.update_ip_addrs(|addrs| {
        addrs.push(IpCidr::from(Ipv4Cidr::new(v4_a, 24))).unwrap();
        addrs.push(IpCidr::from(Ipv4Cidr::new(v4_b, 24))).unwrap();
        addrs.push(IpCidr::from(Ipv6Cidr::new(v6_ll, 64))).unwrap();
        addrs.push(IpCidr::from(Ipv6Cidr::new(v6_g1, 48))).unwrap();
        addrs.push(IpCidr::from(Ipv6Cidr::new(v6_g2, 48))).unwrap();
    });
    assert_eq!(iface.ipv4_addr(), Some(v4_a));
    assert_eq!(iface.ipv6_addr(), Some(v6_ll));
    assert_eq!(
        iface.get_source_address_ipv4(&Ipv4Address::new(192, 168, 5, 99)),
        Some(v4_b)
    );
    assert_eq!(
        iface.get_source_address_ipv4(&Ipv4Address::new(8, 8, 8, 8)),
        Some(v4_a)
    );
    // RFC 6724: link-local destination picks link-local source.
    assert_eq!(
        iface.get_source_address_ipv6(&Ipv6Address::new(0xfe80, 0, 0, 0, 0, 0, 0, 2)),
        v6_ll
    );
    // RFC 6724: global destination picks matching global prefix over link-local.
    assert_eq!(
        iface.get_source_address_ipv6(&Ipv6Address::new(0x2001, 0xdb8, 2, 0, 0, 0, 0, 9)),
        v6_g2
    );
    // RFC 6724: same address wins Rule 1.
    assert_eq!(iface.get_source_address_ipv6(&v6_g1), v6_g1);
    // Loopback destination returns ::1.
    assert_eq!(
        iface.get_source_address_ipv6(&Ipv6Address::LOCALHOST),
        Ipv6Address::LOCALHOST
    );

    // Wire exports round-trip.
    let cidr6 = Ipv6Cidr::new(v6_g1, 48);
    assert!(cidr6.contains_addr(&Ipv6Address::new(0x2001, 0xdb8, 1, 0xffff, 0, 0, 0, 2)));
    assert!(!cidr6.contains_addr(&v6_g2));
    assert!(Ipv6Cidr::LINK_LOCAL_PREFIX.contains_addr(&v6_ll));
    assert!(Ipv6Cidr::LINK_LOCAL_PREFIX.contains_subnet(&Ipv6Cidr::new(v6_ll, 64)));

    assert_eq!(IpVersion::of_packet(&[0x45]), Some(IpVersion::Ipv4));
    assert_eq!(IpVersion::of_packet(&[0x60]), Some(IpVersion::Ipv6));
    assert_eq!(IpVersion::of_packet(&[]), None);
    assert_eq!(IpAddress::Ipv6(v6_ll).version(), IpVersion::Ipv6);

    assert_eq!(IpProtocol::from(6u8), IpProtocol::Tcp);
    assert_eq!(u8::from(IpProtocol::Udp), 17u8);
    assert_eq!(IpProtocol::from(0x3au8), IpProtocol::Icmpv6);
    assert_eq!(IpProtocol::from(0xfeu8), IpProtocol::Unknown(0xfe));

    assert_eq!(EthernetProtocol::from(0x0800u16), EthernetProtocol::Ipv4);
    assert_eq!(u16::from(EthernetProtocol::Arp), 0x0806u16);
    assert_eq!(EthernetProtocol::from(0x86DDu16), EthernetProtocol::Ipv6);
    assert_eq!(
        EthernetProtocol::from(0x1234u16),
        EthernetProtocol::Unknown(0x1234)
    );

    // TCP timestamps OFF by default (matching smoltcp) + toggleable via set_tsval_generator.
    let mut rx = [0u8; 64];
    let mut tx = [0u8; 64];
    let mut runs5 = [tcp::Run::EMPTY; 12];
    let mut sock = tcp_socket(&mut rx[..], &mut tx[..], &mut runs5);
    assert!(
        !sock.timestamp_enabled(),
        "RFC 7323 timestamps must be OFF by default"
    );
    assert!(!sock.conn.settings.offer_timestamps);
    fn custom_tsval() -> u32 {
        42
    }
    sock.set_tsval_generator(Some(custom_tsval));
    assert!(sock.timestamp_enabled());
    assert!(sock.conn.settings.offer_timestamps);
    sock.set_tsval_generator(None);
    assert!(!sock.timestamp_enabled());
    assert!(!sock.conn.settings.offer_timestamps);

    // Routes default IPv4 & IPv6 add/get/remove.
    let gw6 = Ipv6Address::new(0xfe80, 0, 0, 0, 0, 0, 0, 0xff);
    iface.routes_mut().add_default_ipv6_route(gw6).unwrap();
    assert_eq!(iface.routes().get_default_ipv6_route(), Some(gw6));
    assert_eq!(iface.routes_mut().remove_default_ipv6_route(), Some(gw6));
    assert_eq!(iface.routes().get_default_ipv6_route(), None);
}

#[test]
fn socket_enum_size_stays_bounded_by_tcp() {
    let tcp_sz = size_of::<tcp::Socket<'_>>();
    let udp_sz = size_of::<udp::Socket<'_>>();
    #[cfg(feature = "socket-dhcpv4")]
    {
        let dhcp_sz = size_of::<dhcpv4::Socket<'_>>();
        assert!(
            dhcp_sz <= tcp_sz,
            "dhcpv4::Socket ({dhcp_sz}) must not bloat Socket beyond tcp::Socket ({tcp_sz})"
        );
    }
    #[cfg(feature = "socket-dns")]
    {
        let dns_sz = size_of::<dns::Socket<'_>>();
        assert!(
            dns_sz <= tcp_sz,
            "dns::Socket ({dns_sz}) must not bloat Socket beyond tcp::Socket ({tcp_sz})"
        );
    }
    let enum_sz = size_of::<Socket<'_>>();
    let storage_sz = size_of::<SocketStorage<'_>>();
    assert!(udp_sz <= tcp_sz);
    assert!(enum_sz <= tcp_sz + 16);
    assert!(storage_sz <= tcp_sz + 16);
}

#[cfg(feature = "socket-dns")]
#[test]
fn nostd_dns_fixed_slice_query_and_reply() {
    let mut device = FixedLoopback::<8, 1500>::new(Medium::Ip);
    let cfg = Config::for_test(HardwareAddress::Ip, 0x1234_5678);
    let mut iface = Interface::new(cfg, &mut device, Instant::ZERO);
    let client_ip = Ipv4Address::new(10, 0, 0, 1);
    iface.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::Ipv4(client_ip), 24))
            .unwrap();
    });

    // Put a UDP responder on port 53 and a DNS client socket in the SAME
    // fixed-slice SocketSet (zero heap allocation, pure `#![no_std]`)!
    let mut storage = [SocketStorage::EMPTY, SocketStorage::EMPTY];
    let mut sockets = SocketSet::new(&mut storage[..]);
    // The server idle timeout is the test's own choice.
    assert!(sockets.set_dns_timers(dns::DnsTimers::new(1_000)));

    let mut srv_rm = [udp::PacketMetadata::EMPTY; 2];
    let mut srv_rp = [0u8; 512];
    let mut srv_tm = [udp::PacketMetadata::EMPTY; 2];
    let mut srv_tp = [0u8; 512];
    let mut udp_srv = udp::Socket::new(
        udp::PacketBuffer::new(&mut srv_rm[..], &mut srv_rp[..]),
        udp::PacketBuffer::new(&mut srv_tm[..], &mut srv_tp[..]),
    );
    udp_srv.bind(53).unwrap();
    let srv_h = sockets.add(udp_srv);

    let mut query_slots: [Option<dns::DnsQuery>; 2] = [const { None }; 2];
    let dns_h = sockets.add(dns::Socket::new(
        &[IpAddress::Ipv4(client_ip)],
        &mut query_slots[..],
    ));

    let qh = sockets
        .get_mut::<dns::Socket<'_>>(dns_h)
        .start_query(iface.context(), "nostd.example", DnsQueryType::A)
        .unwrap();
    #[cfg(feature = "async")]
    sockets
        .get_mut::<dns::Socket<'_>>(dns_h)
        .register_query_waker(qh, core::task::Waker::noop());

    // Poll transmits DNS query on loopback -> delivered to UDP server on port 53.
    let _ = iface.poll(Instant::from_millis(10), &mut device, &mut sockets);
    let _ = iface.poll(Instant::from_millis(11), &mut device, &mut sockets);
    let mut qbuf = [0u8; 512];
    let (qlen, qmeta) = sockets
        .get_mut::<udp::Socket<'_>>(srv_h)
        .recv_slice(&mut qbuf)
        .unwrap();
    assert!(qlen >= 12);
    assert!(qmeta.endpoint.port >= 1024);

    // Build a valid A reply on the stack (zero heap!) and send it back,
    // its question the query's name in the case the query sent it.
    let qname = &qbuf[12..12 + b"\x05nostd\x07example\x00".len()];
    let mut reply = [0u8; 128];
    let mut pos = 0usize;
    reply[pos..pos + 2].copy_from_slice(&qbuf[0..2]); // TXID
    pos += 2;
    reply[pos..pos + 2].copy_from_slice(&0x8180u16.to_be_bytes()); // QR=1, RD=1, RA=1
    pos += 2;
    reply[pos..pos + 2].copy_from_slice(&1u16.to_be_bytes()); // QDCOUNT=1
    pos += 2;
    reply[pos..pos + 2].copy_from_slice(&1u16.to_be_bytes()); // ANCOUNT=1
    pos += 6; // NSCOUNT=0, ARCOUNT=0
    reply[pos..pos + qname.len()].copy_from_slice(qname);
    pos += qname.len();
    reply[pos..pos + 2].copy_from_slice(&1u16.to_be_bytes()); // QTYPE=A
    pos += 2;
    reply[pos..pos + 2].copy_from_slice(&1u16.to_be_bytes()); // QCLASS=IN
    pos += 2;
    reply[pos..pos + 2].copy_from_slice(&[0xc0, 0x0c]); // pointer to qname
    pos += 2;
    reply[pos..pos + 2].copy_from_slice(&1u16.to_be_bytes()); // TYPE=A
    pos += 2;
    reply[pos..pos + 2].copy_from_slice(&1u16.to_be_bytes()); // CLASS=IN
    pos += 2;
    reply[pos..pos + 4].copy_from_slice(&60u32.to_be_bytes()); // TTL=60
    pos += 4;
    reply[pos..pos + 2].copy_from_slice(&4u16.to_be_bytes()); // RDLENGTH=4
    pos += 2;
    reply[pos..pos + 4].copy_from_slice(&[203, 0, 113, 7]);
    pos += 4;

    sockets
        .get_mut::<udp::Socket<'_>>(srv_h)
        .send_slice(&reply[..pos], qmeta.endpoint)
        .unwrap();

    // Poll transmits reply -> DNS socket receives it and completes!
    let _ = iface.poll(Instant::from_millis(20), &mut device, &mut sockets);
    let _ = iface.poll(Instant::from_millis(21), &mut device, &mut sockets);

    let result = sockets
        .get_mut::<dns::Socket<'_>>(dns_h)
        .get_query_result(qh)
        .unwrap();
    assert_eq!(result.as_slice(), &[IpAddress::v4(203, 0, 113, 7)]);
}

#[cfg(feature = "socket-dhcpv4")]
#[test]
fn nostd_dhcpv4_fixed_slice_poll_boots_and_schedules() {
    let mut device = FixedLoopback::<4, 1514>::new(Medium::Ethernet);
    let mac = EthernetAddress([0x02, 0x00, 0x00, 0x00, 0x00, 0x09]);
    let mut iface = Interface::new(
        Config::for_test(HardwareAddress::Ethernet(mac), 0),
        &mut device,
        Instant::ZERO,
    );
    let mut storage = [SocketStorage::EMPTY; 1];
    let mut sockets = SocketSet::new(&mut storage[..]);
    let h = sockets.add(dhcpv4::Socket::new());
    #[cfg(feature = "async")]
    sockets
        .get_mut::<dhcpv4::Socket<'_>>(h)
        .register_waker(core::task::Waker::noop());
    assert_eq!(
        sockets.get_mut::<dhcpv4::Socket<'_>>(h).poll(),
        Some(dhcpv4::Event::Deconfigured)
    );
    let _ = iface.poll(Instant::ZERO, &mut device, &mut sockets);
    let t_disc = iface
        .poll_at(Instant::ZERO, &sockets)
        .expect("DHCP startup delay scheduled");
    let _ = iface.poll(t_disc, &mut device, &mut sockets);
    assert!(sockets.get::<dhcpv4::Socket<'_>>(h).phase().is_some());
}

#[cfg(feature = "async")]
mod async_waker_tests {
    use core::task::Waker;

    use crate::socket::WakerRegistration;

    // Safe Waker construction without `unsafe` uses `Waker::noop()` in
    // `no_std` (stabilized in Rust 1.85) and `std::task::Wake` when `std` is
    // enabled.
    #[test]
    fn nostd_noop_waker_registration() {
        let mut reg = WakerRegistration::new();
        assert!(!reg.is_registered());
        reg.register(Waker::noop());
        assert!(reg.is_registered());
        // Re-registering the same waker is idempotent.
        reg.register(Waker::noop());
        assert!(reg.is_registered());
        reg.wake();
        assert!(!reg.is_registered());
    }

    #[cfg(feature = "std")]
    mod counting {
        use std::sync::Arc;
        use std::sync::atomic::{AtomicUsize, Ordering};
        use std::task::{Wake, Waker};

        use super::super::*;

        struct Counter(AtomicUsize);

        impl Wake for Counter {
            fn wake(self: Arc<Self>) {
                self.0.fetch_add(1, Ordering::SeqCst);
            }
            fn wake_by_ref(self: &Arc<Self>) {
                self.0.fetch_add(1, Ordering::SeqCst);
            }
        }

        fn make_waker() -> (Arc<Counter>, Waker) {
            let counter = Arc::new(Counter(AtomicUsize::new(0)));
            let waker = Waker::from(Arc::clone(&counter));
            (counter, waker)
        }

        #[test]
        fn tcp_wakers_wake_on_handshake_data_ack_and_close() {
            let mut device = FixedLoopback::<16, 1500>::new(Medium::Ip);
            let mut iface = Interface::new(
                Config::for_test(HardwareAddress::Ip, 0),
                &mut device,
                Instant::ZERO,
            );
            iface.update_ip_addrs(|a| {
                a.push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24)).unwrap();
            });

            let mut storage = [SocketStorage::EMPTY, SocketStorage::EMPTY];
            let mut sockets = SocketSet::new(&mut storage[..]);

            let mut s_rx = [0u8; 64];
            let mut s_tx = [0u8; 64];
            let mut c_rx = [0u8; 64];
            let mut c_tx = [0u8; 64];
            let mut runs6 = [tcp::Run::EMPTY; 12];
            let mut server = tcp_socket(&mut s_rx[..], &mut s_tx[..], &mut runs6);
            server.set_ack_delay(None);
            server.listen(9000).unwrap();

            let mut runs7 = [tcp::Run::EMPTY; 12];
            let mut client = tcp_socket(&mut c_rx[..], &mut c_tx[..], &mut runs7);
            client.set_ack_delay(None);
            client
                .connect(iface.context(), (IpAddress::v4(10, 0, 0, 1), 9000), 41000)
                .unwrap();

            let sh = sockets.add(server);
            let ch = sockets.add(client);

            let (srv_rx_cnt, srv_rx_w) = make_waker();
            let (cli_tx_cnt, cli_tx_w) = make_waker();
            sockets
                .get_mut::<tcp::Socket<'_>>(sh)
                .register_recv_waker(&srv_rx_w);
            sockets
                .get_mut::<tcp::Socket<'_>>(ch)
                .register_send_waker(&cli_tx_w);

            let mut now = Instant::from_millis(1);
            for _ in 0..6 {
                let _ = iface.poll(now, &mut device, &mut sockets);
                now += Duration::from_millis(1);
            }
            assert!(
                srv_rx_cnt.0.load(Ordering::SeqCst) >= 1,
                "server rx_waker wakes on accept"
            );
            assert!(
                cli_tx_cnt.0.load(Ordering::SeqCst) >= 1,
                "client tx_waker wakes on connect"
            );

            // Fill client TX buffer completely (64 bytes), register both wakers.
            let (srv_data_cnt, srv_data_w) = make_waker();
            let (cli_room_cnt, cli_room_w) = make_waker();
            let (cli_rx_cnt, cli_rx_w) = make_waker();
            sockets
                .get_mut::<tcp::Socket<'_>>(sh)
                .register_recv_waker(&srv_data_w);
            assert_eq!(
                sockets
                    .get_mut::<tcp::Socket<'_>>(ch)
                    .send_slice(&[0x5a; 64])
                    .unwrap(),
                64
            );
            assert!(!sockets.get::<tcp::Socket<'_>>(ch).can_send());
            sockets
                .get_mut::<tcp::Socket<'_>>(ch)
                .register_send_waker(&cli_room_w);
            sockets
                .get_mut::<tcp::Socket<'_>>(ch)
                .register_recv_waker(&cli_rx_w);

            for _ in 0..4 {
                let _ = iface.poll(now, &mut device, &mut sockets);
                now += Duration::from_millis(1);
            }
            assert_eq!(
                srv_data_cnt.0.load(Ordering::SeqCst),
                1,
                "server rx wakes on data"
            );
            assert_eq!(
                cli_room_cnt.0.load(Ordering::SeqCst),
                1,
                "client tx wakes when ACK frees room"
            );
            assert_eq!(
                cli_rx_cnt.0.load(Ordering::SeqCst),
                0,
                "client rx must not spuriously wake on pure ACK"
            );

            // Peer closes -> client rx_waker wakes.
            let mut drain = [0u8; 64];
            let _ = sockets
                .get_mut::<tcp::Socket<'_>>(sh)
                .recv_slice(&mut drain)
                .unwrap();
            sockets.get_mut::<tcp::Socket<'_>>(sh).close();
            for _ in 0..4 {
                let _ = iface.poll(now, &mut device, &mut sockets);
                now += Duration::from_millis(1);
            }
            assert_eq!(
                cli_rx_cnt.0.load(Ordering::SeqCst),
                1,
                "client rx wakes on peer FIN"
            );
        }

        #[test]
        fn udp_wakers_wake_on_recv_and_tx_drain_and_close() {
            let mut device = FixedLoopback::<8, 1500>::new(Medium::Ip);
            let mut iface = Interface::new(
                Config::for_test(HardwareAddress::Ip, 0),
                &mut device,
                Instant::ZERO,
            );
            iface.update_ip_addrs(|a| {
                a.push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24)).unwrap();
            });

            let mut storage = [SocketStorage::EMPTY, SocketStorage::EMPTY];
            let mut sockets = SocketSet::new(&mut storage[..]);

            let mut rm1 = [udp::PacketMetadata::EMPTY; 1];
            let mut rp1 = [0u8; 64];
            let mut tm1 = [udp::PacketMetadata::EMPTY; 1];
            let mut tp1 = [0u8; 64];
            let mut u1 = udp::Socket::new(
                udp::PacketBuffer::new(&mut rm1[..], &mut rp1[..]),
                udp::PacketBuffer::new(&mut tm1[..], &mut tp1[..]),
            );
            u1.bind(6000).unwrap();

            let mut rm2 = [udp::PacketMetadata::EMPTY; 1];
            let mut rp2 = [0u8; 64];
            let mut tm2 = [udp::PacketMetadata::EMPTY; 1];
            let mut tp2 = [0u8; 64];
            let mut u2 = udp::Socket::new(
                udp::PacketBuffer::new(&mut rm2[..], &mut rp2[..]),
                udp::PacketBuffer::new(&mut tm2[..], &mut tp2[..]),
            );
            u2.bind(6001).unwrap();

            let h1 = sockets.add(u1);
            let h2 = sockets.add(u2);

            // Fill u1 TX (capacity 1), register tx_waker on u1 and rx_waker on u2.
            sockets
                .get_mut::<udp::Socket<'_>>(h1)
                .send_slice(b"hi", (IpAddress::v4(10, 0, 0, 1), 6001))
                .unwrap();
            assert!(!sockets.get::<udp::Socket<'_>>(h1).can_send());

            let (tx_cnt, tx_w) = make_waker();
            let (rx_cnt, rx_w) = make_waker();
            sockets
                .get_mut::<udp::Socket<'_>>(h1)
                .register_send_waker(&tx_w);
            sockets
                .get_mut::<udp::Socket<'_>>(h2)
                .register_recv_waker(&rx_w);

            // Egress drains u1 TX -> u1 tx_waker wakes, u2 rx_waker does not yet.
            let _ = iface.poll_egress(Instant::from_millis(1), &mut device, &mut sockets);
            assert_eq!(tx_cnt.0.load(Ordering::SeqCst), 1);
            assert_eq!(rx_cnt.0.load(Ordering::SeqCst), 0);

            // Ingress delivers to u2 -> u2 rx_waker wakes.
            assert_eq!(
                iface.poll_ingress_single(Instant::from_millis(1), &mut device, &mut sockets),
                PollIngressSingleResult::SocketStateChanged
            );
            assert_eq!(rx_cnt.0.load(Ordering::SeqCst), 1);

            // Close wakes registered wakers immediately.
            let (close_cnt, close_w) = make_waker();
            sockets
                .get_mut::<udp::Socket<'_>>(h1)
                .register_recv_waker(&close_w);
            sockets.get_mut::<udp::Socket<'_>>(h1).close();
            assert_eq!(close_cnt.0.load(Ordering::SeqCst), 1);
        }
    }
}

#[test]
fn clock_going_backwards_no_panic_no_early_fire_and_resumes_forward() {
    let mut device = FixedLoopback::<16, 1500>::new(Medium::Ip);
    let mut iface = Interface::new(
        Config::for_test(HardwareAddress::Ip, 0),
        &mut device,
        Instant::from_millis(1000),
    );
    iface.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24))
            .unwrap();
    });

    let mut storage = [SocketStorage::EMPTY, SocketStorage::EMPTY];
    let mut sockets = SocketSet::new(&mut storage[..]);

    let mut s_rx = [0u8; 256];
    let mut s_tx = [0u8; 256];
    let mut c_rx = [0u8; 256];
    let mut c_tx = [0u8; 256];
    let mut runs8 = [tcp::Run::EMPTY; 12];
    let mut server = tcp_socket(&mut s_rx[..], &mut s_tx[..], &mut runs8);
    server.set_ack_delay(None);
    server.listen(8080).unwrap();

    let mut runs9 = [tcp::Run::EMPTY; 12];
    let mut client = tcp_socket(&mut c_rx[..], &mut c_tx[..], &mut runs9);
    client.set_ack_delay(None);
    client
        .connect(iface.context(), (IpAddress::v4(10, 0, 0, 1), 8080), 42000)
        .unwrap();

    let sh = sockets.add(server);
    let ch = sockets.add(client);

    // Complete handshake at t = 1000..1005 ms.
    let mut now = Instant::from_millis(1000);
    for _ in 0..6 {
        let _ = iface.poll(now, &mut device, &mut sockets);
        now += Duration::from_millis(1);
    }
    assert_eq!(
        sockets.get::<tcp::Socket<'_>>(ch).state(),
        tcp::State::Established
    );
    assert_eq!(
        sockets.get::<tcp::Socket<'_>>(sh).state(),
        tcp::State::Established
    );

    // Queue data on client and emit SYN/data segment onto loopback, then drop
    // the packet from the loopback by draining into a fresh empty device so
    // the client arms an RTO timer after t = 1010 ms.
    let t_send = Instant::from_millis(1010);
    assert_eq!(
        sockets
            .get_mut::<tcp::Socket<'_>>(ch)
            .send_slice(b"retransmit-me")
            .unwrap(),
        13
    );
    let _ = iface.poll_egress(t_send, &mut device, &mut sockets);
    // Discard the first transmission so only RTO retransmission can deliver it.
    let mut drop_dev = FixedLoopback::<16, 1500>::new(Medium::Ip);
    let rto_at = iface
        .poll_at(t_send, &sockets)
        .expect("RTO timer must be armed");
    assert!(rto_at > t_send);

    // (a) Poll with timestamps earlier than last_now (1010 ms): no panic,
    // nothing fires early, poll_at/poll_delay stay anchored at clamped last_now.
    for earlier in [
        Instant::from_millis(1009),
        Instant::from_millis(500),
        Instant::ZERO,
        Instant::from_millis(-500),
    ] {
        iface.poll_maintenance(earlier);
        let _ = iface.poll_egress(earlier, &mut drop_dev, &mut sockets);
        assert_eq!(
            iface.poll_ingress_single(earlier, &mut drop_dev, &mut sockets),
            PollIngressSingleResult::None
        );
        let _ = iface.poll(earlier, &mut drop_dev, &mut sockets);
        // Nothing was transmitted early onto drop_dev!
        assert_eq!(
            iface.poll_at(earlier, &sockets),
            Some(rto_at),
            "poll_at must stay anchored at RTO deadline when clock goes back"
        );
        let expected_delay =
            Duration::from_micros((rto_at.total_micros() - t_send.total_micros()) as u64);
        assert_eq!(
            iface.poll_delay(earlier, &sockets),
            Some(expected_delay),
            "poll_delay must compute from clamped last_now"
        );
    }

    // (b) Polling with the exact same `now` twice does not panic or fire early.
    let _ = iface.poll(t_send, &mut drop_dev, &mut sockets);
    let _ = iface.poll(t_send, &mut drop_dev, &mut sockets);
    assert!(!sockets.get::<tcp::Socket<'_>>(sh).can_recv());

    // Once time advances past `rto_at` (> last_now), the owed retransmit goes
    // out and the server receives the payload.
    let mut after_rto = rto_at + Duration::from_millis(1);
    for _ in 0..4 {
        let _ = iface.poll(after_rto, &mut drop_dev, &mut sockets);
        after_rto += Duration::from_millis(1);
    }
    let mut buf = [0u8; 32];
    let n = sockets
        .get_mut::<tcp::Socket<'_>>(sh)
        .recv_slice(&mut buf)
        .unwrap();
    assert_eq!(&buf[..n], b"retransmit-me");
}

#[test]
fn clock_large_backwards_jump_and_extreme_instants_then_forward() {
    let mut device = FixedLoopback::<16, 1500>::new(Medium::Ip);
    let mut iface = Interface::new(
        Config::for_test(HardwareAddress::Ip, 0),
        &mut device,
        Instant::from_millis(1_000_000),
    );
    iface.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24))
            .unwrap();
    });

    let mut storage = [SocketStorage::EMPTY, SocketStorage::EMPTY];
    let mut sockets = SocketSet::new(&mut storage[..]);

    let mut rm1 = [udp::PacketMetadata::EMPTY; 2];
    let mut rp1 = [0u8; 64];
    let mut tm1 = [udp::PacketMetadata::EMPTY; 2];
    let mut tp1 = [0u8; 64];
    let mut u1 = udp::Socket::new(
        udp::PacketBuffer::new(&mut rm1[..], &mut rp1[..]),
        udp::PacketBuffer::new(&mut tm1[..], &mut tp1[..]),
    );
    u1.bind(7000).unwrap();

    let mut rm2 = [udp::PacketMetadata::EMPTY; 2];
    let mut rp2 = [0u8; 64];
    let mut tm2 = [udp::PacketMetadata::EMPTY; 2];
    let mut tp2 = [0u8; 64];
    let mut u2 = udp::Socket::new(
        udp::PacketBuffer::new(&mut rm2[..], &mut rp2[..]),
        udp::PacketBuffer::new(&mut tm2[..], &mut tp2[..]),
    );
    u2.bind(7001).unwrap();

    let h1 = sockets.add(u1);
    let h2 = sockets.add(u2);

    // Advance clock to t = 5_000_000 ms, then jump sharply backwards including
    // negative i64::MIN, then forward again.
    let t_hi = Instant::from_millis(5_000_000);
    let _ = iface.poll(t_hi, &mut device, &mut sockets);

    sockets
        .get_mut::<udp::Socket<'_>>(h1)
        .send_slice(b"jump", (IpAddress::v4(10, 0, 0, 1), 7001))
        .unwrap();

    // Extreme backwards poll_at / poll_delay must not panic or underflow.
    let extreme_back = Instant::from_micros_const(i64::MIN);
    assert_eq!(iface.poll_at(extreme_back, &sockets), Some(t_hi));
    assert_eq!(
        iface.poll_delay(extreme_back, &sockets),
        Some(Duration::ZERO)
    );

    // Polling at a large backwards jump still emits queued work safely using
    // the clamped clock without panicking.
    let _ = iface.poll(Instant::from_millis(1), &mut device, &mut sockets);
    let _ = iface.poll(extreme_back, &mut device, &mut sockets);
    let _ = iface.poll(Instant::from_millis(5_000_010), &mut device, &mut sockets);

    let mut buf = [0u8; 16];
    let (n, _) = sockets
        .get_mut::<udp::Socket<'_>>(h2)
        .recv_slice(&mut buf)
        .unwrap();
    assert_eq!(&buf[..n], b"jump");
}

#[test]
fn sub_millisecond_clock_never_regresses() {
    let mut device = FixedLoopback::<8, 1500>::new(Medium::Ip);
    let mut iface = Interface::new(
        Config::for_test(HardwareAddress::Ip, 0),
        &mut device,
        Instant::from_micros(10_500),
    );
    let mut storage = [SocketStorage::EMPTY];
    let mut sockets = SocketSet::new(&mut storage[..]);

    let _ = iface.poll(Instant::from_micros(10_500), &mut device, &mut sockets);
    assert_eq!(iface.context().now(), Instant::from_micros(10_500));

    // Same millisecond (10 ms) but smaller microseconds (10_200 us) must clamp
    // to 10_500 us instead of regressing.
    let _ = iface.poll(Instant::from_micros(10_200), &mut device, &mut sockets);
    assert_eq!(iface.context().now(), Instant::from_micros(10_500));

    // Smaller millisecond (9_900 us) also clamps to >= 10_500 us.
    let _ = iface.poll(Instant::from_micros(9_900), &mut device, &mut sockets);
    assert_eq!(iface.context().now(), Instant::from_micros(10_500));

    // Advancing within the same millisecond (10_800 us) works cleanly.
    let _ = iface.poll(Instant::from_micros(10_800), &mut device, &mut sockets);
    assert_eq!(iface.context().now(), Instant::from_micros(10_800));
}

#[test]
fn socket_set_n3_reverse_udp_stable_under_send_error_and_tcp_remove() {
    let mut storage = [
        SocketStorage::EMPTY,
        SocketStorage::EMPTY,
        SocketStorage::EMPTY,
    ];
    let mut set = SocketSet::new(&mut storage[..]);

    let mut rx0 = [0u8; 32];
    let mut tx0 = [0u8; 32];
    let mut um0 = [udp::PacketMetadata::EMPTY; 1];
    let mut up0 = [0u8; 32];
    let mut um1 = [udp::PacketMetadata::EMPTY; 1];
    let mut up1 = [0u8; 32];
    let mut um2 = [udp::PacketMetadata::EMPTY; 1];
    let mut up2 = [0u8; 32];
    let mut um3 = [udp::PacketMetadata::EMPTY; 1];
    let mut up3 = [0u8; 32];

    let mut runs10 = [tcp::Run::EMPTY; 12];
    let s0 = tcp_socket(&mut rx0[..], &mut tx0[..], &mut runs10);
    let mut u0 = udp::Socket::new(
        udp::PacketBuffer::new(&mut um0[..], &mut up0[..]),
        udp::PacketBuffer::new(&mut um1[..], &mut up1[..]),
    );
    u0.bind(5000).unwrap();
    let mut u1 = udp::Socket::new(
        udp::PacketBuffer::new(&mut um2[..], &mut up2[..]),
        udp::PacketBuffer::new(&mut um3[..], &mut up3[..]),
    );
    u1.bind(5001).unwrap();

    let ht = set.add(s0);
    let hu0 = set.add(u0);
    let rel0 = set.bounds.udp_abs_to_rel(hu0.0).unwrap();

    // Pending send_error referencing rel0 while removing TCP and adding UDP.
    set.udp.send_error = Some(fictionet_interface_datagrams::SendRefusal::TooLarge);
    set.udp.send_error_at = rel0;
    let _ = set.remove(ht);
    assert_eq!(set.bounds.udp_abs_to_rel(hu0.0), Some(rel0));

    let hu1 = set.add(u1);
    let rel1 = set.bounds.udp_abs_to_rel(hu1.0).unwrap();
    assert_ne!(rel0, rel1);
    assert_eq!(set.bounds.udp_abs_to_rel(hu0.0), Some(rel0));
    assert_eq!(set.get::<udp::Socket<'_>>(hu0).endpoint().port, 5000);
    assert_eq!(set.get::<udp::Socket<'_>>(hu1).endpoint().port, 5001);
}

#[cfg(feature = "alloc")]
#[test]
fn socket_set_n3_owned_udp_stable_under_send_error_and_tcp_remove() {
    extern crate alloc;
    use alloc::vec;

    let mut set = SocketSet::new(vec![]);
    let s0 = tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0u8; 32]),
        tcp::SocketBuffer::new(vec![0u8; 32]),
    );
    let mut u0 = udp::Socket::new(
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 1], vec![0u8; 32]),
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 1], vec![0u8; 32]),
    );
    u0.bind(6000).unwrap();
    let mut u1 = udp::Socket::new(
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 1], vec![0u8; 32]),
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 1], vec![0u8; 32]),
    );
    u1.bind(6001).unwrap();

    let ht = set.add(s0);
    let hu0 = set.add(u0);
    let rel0 = set.bounds.udp_abs_to_rel(hu0.0).unwrap();

    set.udp.send_error = Some(fictionet_interface_datagrams::SendRefusal::TooLarge);
    set.udp.send_error_at = rel0;
    let _ = set.remove(ht);
    assert_eq!(set.bounds.udp_abs_to_rel(hu0.0), Some(rel0));

    let hu1 = set.add(u1);
    let rel1 = set.bounds.udp_abs_to_rel(hu1.0).unwrap();
    assert_ne!(rel0, rel1);
    assert_eq!(set.bounds.udp_abs_to_rel(hu0.0), Some(rel0));
    assert_eq!(set.get::<udp::Socket<'_>>(hu0).endpoint().port, 6000);
    assert_eq!(set.get::<udp::Socket<'_>>(hu1).endpoint().port, 6001);
}

#[test]
fn select_transport_wake_keeps_owed_tcp_resets_active() {
    assert_eq!(
        fictionet_stack::facade::select_transport_wake(0, 1, 42, 0, 100),
        42
    );
    assert_eq!(
        fictionet_stack::facade::select_transport_wake(0, 0, 42, 0, 100),
        u64::MAX
    );
    assert_eq!(
        fictionet_stack::facade::select_transport_wake(0, 1, 200, 1, 100),
        100
    );
}

#[test]
fn socket_set_holds_configured_tcp_resets() {
    let mut storage = [];
    assert!(SocketSet::with_reset_capacity(&mut storage[..], 0).is_none());
    exercise_reset_capacity(1);
    #[cfg(feature = "alloc")]
    exercise_reset_capacity(5);
    #[cfg(not(feature = "alloc"))]
    assert!(SocketSet::with_reset_capacity(&mut [][..], 5).is_none());
}

#[cfg(not(feature = "alloc"))]
#[test]
fn a_heap_free_socket_set_uses_borrowed_reset_and_listener_storage() {
    let mut storage = [];
    let mut resets = [fictionet_layer_tcp::NO_RESET; 5];
    let mut listeners = [fictionet_layer_tcp::NO_LISTENER; 34];
    let mut sockets =
        SocketSet::with_tcp_storage(&mut storage[..], &mut resets, &mut listeners).unwrap();
    check_reset_capacity(&mut sockets, 5, 34);
}

fn exercise_reset_capacity(capacity: u32) {
    let mut storage = [];
    let listeners = if capacity > 1 { 34 } else { 1 };
    let mut sockets =
        SocketSet::with_tcp_capacities(&mut storage[..], capacity as usize, listeners).unwrap();
    check_reset_capacity(&mut sockets, capacity, listeners);
}

fn check_reset_capacity(sockets: &mut SocketSet<'_>, capacity: u32, listeners: usize) {
    use fictionet_layer_tcp::{ACK, Arrived, Syns};
    use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary};

    assert_eq!(sockets.tcp.listeners.as_ref().len(), listeners);
    let network = Network::V4 {
        source: 0x0a00_0001,
        destination: 0x0a00_0002,
    };
    for acknowledgment in 1..=capacity + 1 {
        let segment = Outgoing {
            source_port: 2000,
            destination_port: 3000,
            sequence: 1,
            acknowledgment,
            flags: ACK,
            window: 512,
            urgent: 0,
            options: Summary::absent(),
        };
        let mut bytes = [0; 20];
        assert!(segment::write(&network, &segment, &[], 20, &mut bytes));
        let result = sockets.tcp.take(&network, &bytes, Syns::Taken, 0);
        assert_eq!(
            result,
            if acknowledgment <= capacity {
                Arrived::Closed
            } else {
                Arrived::Untaken
            }
        );
    }
    let mut frame = [0; 20];
    for sequence in 1..=capacity {
        assert!(sockets.tcp.pull(&mut frame, 0).is_some());
        assert_eq!(frame[4..8], sequence.to_be_bytes());
    }
    assert!(sockets.tcp.pull(&mut frame, 0).is_none());
}

#[cfg(not(feature = "alloc"))]
#[test]
fn tcp_socket_uses_caller_provisioned_run_tables() {
    let mut rx = [0; 64];
    let mut tx = [0; 64];
    let mut early = [tcp::Run::EMPTY; 5];
    let mut sacked = [tcp::Run::EMPTY; 6];
    let mut flight = [tcp::Run::EMPTY; fictionet_layer_tcp::flight_runs_for(64)];
    let mut socket = tcp::Socket::with_run_storage(
        tcp::SocketBuffer::new(&mut rx[..]),
        tcp::SocketBuffer::new(&mut tx[..]),
        &mut early,
        &mut sacked,
        &mut flight,
    )
    .expect("flight places for the send buffer");
    for start in [2, 4, 6, 8, 10] {
        assert!(
            socket.conn.early.add(start, start + 1),
            "receive run {start}"
        );
        assert!(socket.conn.sacked.add(start, start + 1), "SACK run {start}");
    }
    assert!(!socket.conn.early.add(12, 13));
    assert!(socket.conn.sacked.add(12, 13));
    assert!(!socket.conn.sacked.add(14, 15));
}

#[cfg(not(feature = "alloc"))]
#[test]
fn tcp_socket_checks_caller_provided_flight_storage() {
    let mut rx = [0; 64];
    let mut tx = [0; 8_192];
    let mut early = [tcp::Run::EMPTY; 1];
    let mut sacked = [tcp::Run::EMPTY; 1];
    let mut flight = [tcp::Run::EMPTY; fictionet_layer_tcp::flight_runs_for(8_192)];
    let short = flight.len() - 1;
    assert!(
        tcp::Socket::with_run_storage(
            tcp::SocketBuffer::new(&mut rx[..]),
            tcp::SocketBuffer::new(&mut tx[..]),
            &mut early,
            &mut sacked,
            &mut flight[..short],
        )
        .is_none()
    );
    assert!(
        tcp::Socket::with_run_storage(
            tcp::SocketBuffer::new(&mut rx[..]),
            tcp::SocketBuffer::new(&mut tx[..]),
            &mut early,
            &mut sacked,
            &mut flight,
        )
        .is_some()
    );
}

#[cfg(feature = "alloc")]
#[test]
fn tcp_socket_uses_the_requested_receive_run_capacity() {
    let mut rx = [0; 64];
    let mut tx = [0; 64];
    let mut socket = tcp::Socket::with_receive_run_capacity(
        tcp::SocketBuffer::new(&mut rx[..]),
        tcp::SocketBuffer::new(&mut tx[..]),
        2,
    )
    .expect("configured TCP storage");
    assert!(socket.conn.early.add(2, 3));
    assert!(socket.conn.early.add(4, 5));
    assert!(!socket.conn.early.add(6, 7));
}

#[cfg(not(feature = "alloc"))]
#[test]
fn caller_arenas_support_more_addresses_and_groups_than_the_inline_interface() {
    use fictionet_layer_ip as ip;
    use fictionet_layer_link as link;
    use fictionet_layer_udp::AddressList;

    const IP_LIMITS: ip::Limits = {
        let mut limits = ip::Limits::new(1500, 2048);
        limits.addresses4 = 6;
        limits.multicast_groups.0 = 10;
        limits
    };
    const IP: ip::Layout = ip::layout(&IP_LIMITS);
    const LINK_LIMITS: link::Config = link::Config {
        addresses: IP.addresses4,
        ..link::Config::DEFAULT
    };
    const LINK: link::Layout = link::layout(&LINK_LIMITS);

    struct IpMemory;
    impl ip::Memory for IpMemory {
        type Addresses4 = [ip::Cidr4; IP.addresses4];
        type Addresses6 = [ip::Cidr6; IP.addresses6];
        type Routes4 = [ip::Route4; IP.routes4];
        type Routes6 = [ip::Route6; IP.routes6];
        type Slots = [ip::Slot; IP.slots];
        type Reassembly = [u8; IP.reassembly_bytes];
        type Messages = [ip::Message; IP.messages];
        type MessageBytes = [u8; IP.messages_bytes];
        type PathMtu4 = [ip::PathMtu4; IP.path_mtu_entries.0];
        type PathMtu6 = [ip::Pmtu6; IP.path_mtu_entries.1];
        type Groups4 = [u32; IP.multicast_groups.0];
        type Groups6 = [u128; IP.multicast_groups.1];
        type Peers = [ip::Peer; IP.peers];
    }

    struct LinkMemory;
    impl link::Memory for LinkMemory {
        type Addresses = [u32; LINK.addresses];
        type Neighbours = [link::Neighbour; LINK.neighbours];
        type Own = [link::nd::Own; LINK.addresses6];
        type Neighbours6 = [link::nd::Neighbour6; LINK.neighbours6];
        type Routers6 = [link::nd::Router6; LINK.routers6];
        type Destinations6 = [link::nd::Dest6; LINK.destinations6];
        type Owed = [link::Owed; LINK.owed];
        type OwedUp = [link::OwedUp; LINK.owed_up];
    }

    let ip_arenas = ip::Arenas::<IpMemory> {
        addresses4: [ip::NO_CIDR4; IP.addresses4],
        addresses6: [ip::NO_CIDR6; IP.addresses6],
        routes4: [ip::NO_ROUTE4; IP.routes4],
        routes6: [ip::NO_ROUTE6; IP.routes6],
        slots: [ip::FREE; IP.slots],
        reassembly: [0; IP.reassembly_bytes],
        messages: [ip::NO_MESSAGE; IP.messages],
        message_bytes: [0; IP.messages_bytes],
        path_mtu4: [ip::NO_PMTU4; IP.path_mtu_entries.0],
        path_mtu6: [ip::NO_PMTU6; IP.path_mtu_entries.1],
        groups4: [ip::NO_GROUP4; IP.multicast_groups.0],
        groups6: [ip::NO_GROUP6; IP.multicast_groups.1],
        peers: [ip::NO_PEER; IP.peers],
    };
    let link_arenas = link::Arenas::<LinkMemory> {
        addresses: [0; LINK.addresses],
        broadcasts: [0; LINK.addresses],
        neighbours: [link::NO_NEIGHBOUR; LINK.neighbours],
        own: [link::nd::NO_OWN; LINK.addresses6],
        neighbours6: [link::nd::NO_NEIGHBOUR6; LINK.neighbours6],
        routers6: [link::nd::NO_ROUTER6; LINK.routers6],
        destinations6: [link::nd::NO_DEST6; LINK.destinations6],
        owed: [link::NOTHING_OWED; LINK.owed],
        owed_up: [link::NOTHING_UP; LINK.owed_up],
    };
    let mut config = Config::for_test(HardwareAddress::Ip, 0);
    config.ip_limits = Some(IP_LIMITS);
    config.link_limits = LINK_LIMITS;
    let mut device = FixedLoopback::<4, 1500>::new(Medium::Ip);
    let mut iface =
        Interface::<IpMemory, LinkMemory, { IP.addresses4 + IP.addresses6 }>::with_arenas(
            config,
            &mut device,
            Instant::ZERO,
            ip_arenas,
            link_arenas,
            [ip::NO_CIDR6; IP.addresses6],
        )
        .unwrap();

    iface.update_ip_addrs(|addresses| {
        for host in 1..=6 {
            assert_eq!(
                addresses.push(IpCidr::new(IpAddress::v4(10, 0, 0, host), 24)),
                Ok(())
            );
        }
        let overflow = IpCidr::new(IpAddress::v4(10, 0, 0, 7), 24);
        assert_eq!(addresses.push(overflow), Err(overflow));
    });
    assert_eq!(iface.stack.addresses4().len(), IP.addresses4);
    for group in 1..=10 {
        assert!(iface.join_multicast_group(IpAddress::v4(239, 0, 0, group)));
    }
    assert!(!iface.join_multicast_group(IpAddress::v4(239, 0, 0, 11)));

    let mut sockets = [];
    let mut ipv4 = [0; IP.addresses4];
    let mut ipv6 = [0; IP.addresses6];
    let mut sockets =
        SocketSet::new(&mut sockets[..]).with_udp_address_storage(&mut ipv4, &mut ipv6);
    iface.sync_sockets_slow(&mut sockets);
    assert_eq!(
        sockets.udp_addresses.ipv4(),
        &[
            0x0a00_0001,
            0x0a00_0002,
            0x0a00_0003,
            0x0a00_0004,
            0x0a00_0005,
            0x0a00_0006
        ]
    );
}

/// A TCP socket on `rx` and `tx`. Without `alloc` its three run tables are
/// four places each of `runs`, the test's own choice.
fn tcp_socket<'a>(
    rx: &'a mut [u8],
    tx: &'a mut [u8],
    runs: &'a mut [tcp::Run; 12],
) -> tcp::Socket<'a> {
    #[cfg(feature = "alloc")]
    {
        let _ = runs;
        tcp::Socket::new(tcp::SocketBuffer::new(rx), tcp::SocketBuffer::new(tx))
    }
    #[cfg(not(feature = "alloc"))]
    {
        let (early, rest) = runs.split_at_mut(4);
        let (sacked, flight) = rest.split_at_mut(4);
        tcp::Socket::with_run_storage(
            tcp::SocketBuffer::new(rx),
            tcp::SocketBuffer::new(tx),
            early,
            sacked,
            flight,
        )
        .expect("flight places for the send buffer")
    }
}
