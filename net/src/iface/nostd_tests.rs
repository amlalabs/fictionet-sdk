//! `#![no_std]`, zero-heap unit tests for `fictionet-net`: fixed-slice
//! `SocketSet`, `FixedLoopback`, bounded polling, facade helpers, wire
//! exports, TCP timestamp toggle, and `core::task::Waker` registration.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::iface::{
    Config, Interface, PollIngressSingleResult, PollResult, SocketSet, SocketStorage,
};
use crate::phy::{FixedLoopback, Medium};
use crate::socket::{tcp, udp};
use crate::time::{Duration, Instant};
use crate::wire::{
    EthernetAddress, EthernetProtocol, HardwareAddress, IpAddress, IpCidr, IpProtocol, IpVersion,
    Ipv4Address, Ipv4Cidr, Ipv6Address, Ipv6Cidr,
};

#[test]
fn nostd_tcp_and_udp_over_fixed_slice_and_loopback() {
    let mut device = FixedLoopback::<16, 1500>::new(Medium::Ip);
    let mut iface = Interface::new(Config::new(HardwareAddress::Ip), &mut device, Instant::ZERO);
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
    let mut server = tcp::Socket::new(
        tcp::SocketBuffer::new(&mut s_rx[..]),
        tcp::SocketBuffer::new(&mut s_tx[..]),
    );
    server.set_ack_delay(None);
    server.listen(8080).unwrap();

    let mut client = tcp::Socket::new(
        tcp::SocketBuffer::new(&mut c_rx[..]),
        tcp::SocketBuffer::new(&mut c_tx[..]),
    );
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
    let _ = sockets.add(tcp::Socket::new(
        tcp::SocketBuffer::new(&mut rx1[..]),
        tcp::SocketBuffer::new(&mut tx1[..]),
    ));
    let _ = sockets.add(tcp::Socket::new(
        tcp::SocketBuffer::new(&mut rx2[..]),
        tcp::SocketBuffer::new(&mut tx2[..]),
    ));
}

#[test]
fn facade_helpers_and_wire_exports() {
    let mut device = FixedLoopback::<4, 1514>::new(Medium::Ethernet);
    let mac1 = EthernetAddress([0x02, 0x00, 0x00, 0x00, 0x00, 0x01]);
    let mac2 = EthernetAddress([0x02, 0x00, 0x00, 0x00, 0x00, 0x02]);
    let mut iface = Interface::new(
        Config::new(HardwareAddress::Ethernet(mac1)),
        &mut device,
        Instant::ZERO,
    );
    assert_eq!(iface.hardware_addr(), HardwareAddress::Ethernet(mac1));
    iface.set_hardware_addr(HardwareAddress::Ethernet(mac2));
    assert_eq!(iface.hardware_addr(), HardwareAddress::Ethernet(mac2));

    // Reassembly timeout default (60s) and mutation.
    assert_eq!(iface.reassembly_timeout(), Duration::from_secs(60));
    iface.set_reassembly_timeout(Duration::from_secs(30));
    assert_eq!(iface.reassembly_timeout(), Duration::from_secs(30));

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

    // TCP timestamps ON by default + toggleable via set_tsval_generator.
    let mut rx = [0u8; 64];
    let mut tx = [0u8; 64];
    let mut sock = tcp::Socket::new(
        tcp::SocketBuffer::new(&mut rx[..]),
        tcp::SocketBuffer::new(&mut tx[..]),
    );
    assert!(
        sock.timestamp_enabled(),
        "RFC 7323 timestamps must be ON by default"
    );
    sock.set_tsval_generator(None);
    assert!(!sock.timestamp_enabled());
    fn custom_tsval() -> u32 {
        42
    }
    sock.set_tsval_generator(Some(custom_tsval));
    assert!(sock.timestamp_enabled());

    // Routes default IPv4 & IPv6 add/get/remove.
    let gw6 = Ipv6Address::new(0xfe80, 0, 0, 0, 0, 0, 0, 0xff);
    iface.routes_mut().add_default_ipv6_route(gw6).unwrap();
    assert_eq!(iface.routes().get_default_ipv6_route(), Some(gw6));
    assert_eq!(iface.routes_mut().remove_default_ipv6_route(), Some(gw6));
    assert_eq!(iface.routes().get_default_ipv6_route(), None);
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
            let mut iface =
                Interface::new(Config::new(HardwareAddress::Ip), &mut device, Instant::ZERO);
            iface.update_ip_addrs(|a| {
                a.push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24)).unwrap();
            });

            let mut storage = [SocketStorage::EMPTY, SocketStorage::EMPTY];
            let mut sockets = SocketSet::new(&mut storage[..]);

            let mut s_rx = [0u8; 64];
            let mut s_tx = [0u8; 64];
            let mut c_rx = [0u8; 64];
            let mut c_tx = [0u8; 64];
            let mut server = tcp::Socket::new(
                tcp::SocketBuffer::new(&mut s_rx[..]),
                tcp::SocketBuffer::new(&mut s_tx[..]),
            );
            server.set_ack_delay(None);
            server.listen(9000).unwrap();

            let mut client = tcp::Socket::new(
                tcp::SocketBuffer::new(&mut c_rx[..]),
                tcp::SocketBuffer::new(&mut c_tx[..]),
            );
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
            let mut iface =
                Interface::new(Config::new(HardwareAddress::Ip), &mut device, Instant::ZERO);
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
