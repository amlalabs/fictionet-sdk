//! `#![no_std]`, zero-heap unit tests for `fictionet-net`: fixed-slice
//! `SocketSet`, `FixedLoopback`, bounded polling, facade helpers, wire
//! exports, TCP timestamp toggle, and `core::task::Waker` registration.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::iface::{
    Config, Interface, PollIngressSingleResult, PollResult, SocketSet, SocketStorage,
};
use crate::phy::{FixedLoopback, Medium};
use crate::socket::{Socket, tcp, udp};
use crate::time::{Duration, Instant};
use crate::wire::{
    EthernetAddress, EthernetProtocol, HardwareAddress, IpAddress, IpCidr, IpProtocol, IpVersion,
    Ipv4Address, Ipv4Cidr, Ipv6Address, Ipv6Cidr,
};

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

    let slice = &mut sockets.tcp.slots_mut().as_mut()[..1];
    let mut udp = sockets
        .udp
        .make_tx_view::<false, true>(slice, &sockets.udp_addresses, 0);
    assert!(matches!(
        iface.stack.prepare_udp_eth(&mut udp),
        UdpEthStep::Retry
    ));
    assert_ne!(udp.deferred_at, u64::MAX, "UDP was told the datagram waits");
    let mut frame = [0; 1514];
    for now in [0, 1000, 2000] {
        let _ = iface.stack.advance_clock(now);
        while let Some(step) = iface.stack.prepare_lower() {
            iface
                .stack
                .emit_lower(&step, &mut frame[..step.frame_len()]);
        }
    }

    let _ = iface.stack.advance_clock(3000);
    assert!(matches!(
        iface.stack.prepare_udp_eth(&mut udp),
        UdpEthStep::Retry
    ));
    assert_eq!(udp.deferred_at, 3000);
    while let Some(step) = iface.stack.prepare_lower() {
        iface
            .stack
            .emit_lower(&step, &mut frame[..step.frame_len()]);
    }
    // The pull that follows hands IP the link's failure, which unblocks UDP.
    struct Unblocks<'u, U>(&'u mut U);
    impl<U: fictionet_core::layer::Layer> fictionet_stack::Upper for Unblocks<'_, U> {
        fn arrive<'a>(
            &mut self,
            _now: u64,
            above: fictionet_layer_ip::Above<'a>,
        ) -> Option<fictionet_layer_ip::Refusal<'a>> {
            Some(fictionet_core::layer::PairRefusal::Neither(above))
        }
        fn unblocked(&mut self) {
            self.0.unblocked();
        }
    }
    let _ = iface.stack.poll_maintenance_now(&mut Unblocks(&mut udp));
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
        Config::for_test(HardwareAddress::Ethernet(mac1), 0),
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

    // TCP timestamps OFF by default (matching smoltcp) + toggleable via set_tsval_generator.
    let mut rx = [0u8; 64];
    let mut tx = [0u8; 64];
    let mut sock = tcp::Socket::new(
        tcp::SocketBuffer::new(&mut rx[..]),
        tcp::SocketBuffer::new(&mut tx[..]),
    );
    assert!(
        !sock.timestamp_enabled(),
        "RFC 7323 timestamps must be OFF by default"
    );
    fn custom_tsval() -> u32 {
        42
    }
    sock.set_tsval_generator(Some(custom_tsval));
    assert!(sock.timestamp_enabled());
    sock.set_tsval_generator(None);
    assert!(!sock.timestamp_enabled());

    // Routes default IPv4 & IPv6 add/get/remove.
    let gw6 = Ipv6Address::new(0xfe80, 0, 0, 0, 0, 0, 0, 0xff);
    iface.routes_mut().add_default_ipv6_route(gw6).unwrap();
    let route = Some(super::Route::new_ipv6_gateway(gw6));
    assert_eq!(iface.routes().get_default_ipv6_route(), route);
    assert_eq!(iface.routes_mut().remove_default_ipv6_route(), route);
    assert_eq!(iface.routes().get_default_ipv6_route(), None);
}

/// The routes beyond the default ones go to IP's static routes, with
/// smoltcp's expiry kept through its millisecond; a default route goes to
/// IP's default gateway unless it expires or goes through one of the
/// interface's own addresses, as the route `any_ip` reads does.
#[test]
fn routes_beyond_the_defaults_reach_ip_static_routes() {
    let own = [IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24)];
    let mut routes = super::Routes::new();
    routes
        .add_default_ipv4_route(Ipv4Address::new(10, 0, 0, 254))
        .unwrap();
    routes.update(|r| {
        r.push(super::Route {
            cidr: IpCidr::new(IpAddress::v4(192, 0, 2, 0), 24),
            via_router: IpAddress::v4(10, 0, 0, 9),
            preferred_until: None,
            expires_at: Some(Instant::from_micros(5_500)),
        })
        .unwrap();
        r.push(super::Route::new_ipv6_gateway(Ipv6Address::new(
            0xfe80, 0, 0, 0, 0, 0, 0, 1,
        )))
        .unwrap();
    });
    let routing = routes.routing(&own);
    assert_eq!(routing.gateway4, 0x0a00_00fe);
    assert_eq!(routing.gateway6, 0xfe80_0000_0000_0000_0000_0000_0000_0001);
    assert_eq!(routing.routes4_len, 1);
    assert_eq!(
        routing.routes4[0],
        fictionet_layer_ip::Route4 {
            prefix: 0xc000_0200,
            prefix_len: 24,
            gateway: 0x0a00_0009,
            expires_at: 6,
        }
    );

    routes.update(|r| {
        r.clear();
        r.push(super::Route::new_ipv4_gateway(Ipv4Address::new(
            10, 0, 0, 1,
        )))
        .unwrap();
    });
    let routing = routes.routing(&own);
    assert_eq!(routing.gateway4, 0);
    assert_eq!(routing.routes4_len, 1);
    assert_eq!(routing.routes4[0].gateway, 0x0a00_0001);
    assert_eq!(routing.routes4[0].expires_at, u64::MAX);
}

#[test]
fn socket_enum_size_stays_bounded_by_tcp() {
    let tcp_sz = size_of::<tcp::Socket<'_>>();
    let udp_sz = size_of::<udp::Socket<'_>>();
    let enum_sz = size_of::<Socket<'_>>();
    let storage_sz = size_of::<SocketStorage<'_>>();
    assert!(udp_sz <= tcp_sz);
    assert!(enum_sz <= tcp_sz + 16);
    assert!(storage_sz <= tcp_sz + 16);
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

    let s0 = tcp::Socket::new(
        tcp::SocketBuffer::new(&mut rx0[..]),
        tcp::SocketBuffer::new(&mut tx0[..]),
    );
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
    set.udp.send_error = Some(fictionet_interface_datagrams::SendRefusal::TooLarge(576));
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

    set.udp.send_error = Some(fictionet_interface_datagrams::SendRefusal::TooLarge(576));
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
fn udp_rows_reverse_out_of_bounds_returns_none() {
    use super::{UdpRowsMut, UdpRowsRef};
    use fictionet_core::layer::Rows;

    let empty_ref = UdpRowsRef::<true>(&[]);
    assert!(empty_ref.row(0).is_none());
    assert!(empty_ref.row(1).is_none());

    let mut empty_storage: [SocketStorage<'_>; 0] = [];
    let mut empty_mut = UdpRowsMut::<true>(&mut empty_storage[..]);
    assert!(empty_mut.row(0).is_none());
    assert!(empty_mut.row_mut(0).is_none());

    let mut one_storage = [SocketStorage::EMPTY];
    let one_ref = UdpRowsRef::<true>(&one_storage[..]);
    assert!(one_ref.row(1).is_none());
    let mut one_mut = UdpRowsMut::<true>(&mut one_storage[..]);
    assert!(one_mut.row(1).is_none());
    assert!(one_mut.row_mut(1).is_none());
}

#[test]
fn ordinary_udp_bootstrap_binding_is_exclusive_and_revocable() {
    use crate::iface::BootstrapRefusal;
    use crate::phy::Device;
    use crate::wire::IpEndpoint;

    let mut device = FixedLoopback::<8, 1514>::new(Medium::Ethernet);
    let mac = EthernetAddress([2, 0, 0, 0, 0, 1]);
    let mut iface = Interface::new(
        Config::for_test(HardwareAddress::Ethernet(mac), 7),
        &mut device,
        Instant::ZERO,
    );
    let mut storage = [SocketStorage::EMPTY, SocketStorage::EMPTY];
    let mut sockets = SocketSet::new(&mut storage[..]);
    let mut tx_meta = [udp::PacketMetadata::EMPTY; 2];
    let mut tx = [0; 64];
    let client = sockets.add(udp::Socket::new(
        udp::PacketBuffer::new(&mut [][..], &mut [][..]),
        udp::PacketBuffer::new(&mut tx_meta[..], &mut tx[..]),
    ));
    assert_eq!(
        sockets.permit_ipv4_bootstrap(client),
        Err(BootstrapRefusal::NotBound)
    );
    sockets.get_mut::<udp::Socket<'_>>(client).bind(68).unwrap();

    let mut duplicate = udp::Socket::new(
        udp::PacketBuffer::new(&mut [][..], &mut [][..]),
        udp::PacketBuffer::new(&mut [][..], &mut [][..]),
    );
    duplicate.bind(68).unwrap();
    let duplicate = sockets.add(duplicate);
    assert_eq!(
        sockets.permit_ipv4_bootstrap(client),
        Err(BootstrapRefusal::PortShared)
    );
    let _ = sockets.remove(duplicate);
    sockets.permit_ipv4_bootstrap(client).unwrap();

    let metadata = udp::UdpMetadata {
        endpoint: IpEndpoint::new(IpAddress::Ipv4(Ipv4Address::BROADCAST), 67),
        local_address: Some(IpAddress::Ipv4(Ipv4Address::UNSPECIFIED)),
        meta: crate::phy::PacketMeta::default(),
    };
    sockets
        .get_mut::<udp::Socket<'_>>(client)
        .send_slice(b"bootstrap", metadata)
        .unwrap();
    let _ = iface.poll_egress(Instant::ZERO, &mut device, &mut sockets);
    let frame = device.receive(Instant::ZERO).expect("bootstrap datagram");
    assert_eq!(&frame[26..30], &[0, 0, 0, 0]);
    assert_eq!(&frame[30..34], &[255, 255, 255, 255]);
    assert_eq!(&frame[38..40], &17u16.to_be_bytes());
    assert_eq!(&frame[42..51], b"bootstrap");
    assert_eq!(&frame[51..], &[0; 9]);
    device.release();

    sockets
        .get_mut::<udp::Socket<'_>>(client)
        .send_slice(b"revoked", metadata)
        .unwrap();
    sockets.end_ipv4_bootstrap(client);
    let _ = iface.poll_egress(Instant::ZERO, &mut device, &mut sockets);
    assert!(device.receive(Instant::ZERO).is_none());
    assert!(!sockets.has_ipv4_bootstrap());
    assert_eq!(sockets.get::<udp::Socket<'_>>(client).send_queue(), 0);
}

/// Closing an IPv6 TCP socket whose SYN was deferred during duplicate address
/// detection and later calling `abort()` on the already-closed socket must not
/// leave `poll_at` requesting an immediate wake forever while `poll` sends
/// nothing.
#[test]
fn aborting_closed_deferred_ipv6_tcp_socket_does_not_busy_poll() {
    use crate::phy::Device;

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
            .push(IpCidr::new(
                IpAddress::Ipv6(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 1)),
                64,
            ))
            .unwrap();
    });

    let mut rx = [0u8; 256];
    let mut tx = [0u8; 256];
    let sock = tcp::Socket::new(
        tcp::SocketBuffer::new(&mut rx[..]),
        tcp::SocketBuffer::new(&mut tx[..]),
    );
    let mut storage = [SocketStorage::EMPTY];
    let mut sockets = SocketSet::new(&mut storage[..]);
    let handle = sockets.add(sock);

    let t0 = Instant::ZERO;
    let _ = iface.poll(t0, &mut device, &mut sockets);
    while device.receive(t0).is_some() {
        device.release();
    }

    let t_open = Instant::from_micros(54);
    {
        let mut cx = iface.context();
        sockets
            .get_mut::<tcp::Socket<'_>>(handle)
            .connect(
                &mut cx,
                (
                    IpAddress::Ipv6(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 2)),
                    50547,
                ),
                50546,
            )
            .unwrap();
    }
    let _ = iface.poll(t_open, &mut device, &mut sockets);
    while device.receive(t_open).is_some() {
        device.release();
    }
    assert_eq!(
        sockets.get::<tcp::Socket<'_>>(handle).state(),
        tcp::State::SynSent
    );

    let t_close = Instant::from_micros(128);
    sockets.get_mut::<tcp::Socket<'_>>(handle).close();
    let _ = iface.poll(t_close, &mut device, &mut sockets);
    while device.receive(t_close).is_some() {
        device.release();
    }
    // Second quiet poll in the same millisecond settles TCP's quiet due_at to
    // FAR while deferred_mask still holds DEFERRED_ROWS at deferred_at = 0.
    let t_settle = Instant::from_micros(500);
    let _ = iface.poll(t_settle, &mut device, &mut sockets);

    let t_abort = Instant::from_micros(2_148);
    let _ = iface.poll(t_abort, &mut device, &mut sockets);
    sockets.get_mut::<tcp::Socket<'_>>(handle).abort();
    let _ = iface.poll(t_abort, &mut device, &mut sockets);
    assert!(
        device.receive(t_abort).is_none(),
        "nothing sent on abort of closed socket"
    );
    let wake = iface.poll_at(t_abort, &sockets);
    assert!(
        wake.is_none_or(|w| w > t_abort),
        "poll_at must not request an immediate busy-poll wake at {t_abort:?}, got {wake:?}"
    );
}

/// Multiple IPv6 UDP sockets deferred while the local IPv6 address is tentative
/// must all settle in one poll instead of leaving remaining sockets un-deferred
/// so `poll_at` immediately wakes the driver again while sending nothing.
#[test]
fn multiple_deferred_ipv6_udp_sockets_settle_in_one_poll_without_immediate_rewake() {
    use crate::phy::Device;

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
            .push(IpCidr::new(
                IpAddress::Ipv6(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 1)),
                64,
            ))
            .unwrap();
    });

    let mut rx_m0 = [udp::PacketMetadata::EMPTY; 2];
    let mut rx_b0 = [0u8; 64];
    let mut tx_m0 = [udp::PacketMetadata::EMPTY; 2];
    let mut tx_b0 = [0u8; 64];
    let mut s0 = udp::Socket::new(
        udp::PacketBuffer::new(&mut rx_m0[..], &mut rx_b0[..]),
        udp::PacketBuffer::new(&mut tx_m0[..], &mut tx_b0[..]),
    );
    s0.bind(41202).unwrap();

    let mut rx_m1 = [udp::PacketMetadata::EMPTY; 2];
    let mut rx_b1 = [0u8; 64];
    let mut tx_m1 = [udp::PacketMetadata::EMPTY; 2];
    let mut tx_b1 = [0u8; 64];
    let mut s1 = udp::Socket::new(
        udp::PacketBuffer::new(&mut rx_m1[..], &mut rx_b1[..]),
        udp::PacketBuffer::new(&mut tx_m1[..], &mut tx_b1[..]),
    );
    s1.bind(41203).unwrap();

    let mut rx_m2 = [udp::PacketMetadata::EMPTY; 2];
    let mut rx_b2 = [0u8; 64];
    let mut tx_m2 = [udp::PacketMetadata::EMPTY; 2];
    let mut tx_b2 = [0u8; 64];
    let mut s2 = udp::Socket::new(
        udp::PacketBuffer::new(&mut rx_m2[..], &mut rx_b2[..]),
        udp::PacketBuffer::new(&mut tx_m2[..], &mut tx_b2[..]),
    );
    s2.bind(41204).unwrap();

    let mut storage = [
        SocketStorage::EMPTY,
        SocketStorage::EMPTY,
        SocketStorage::EMPTY,
    ];
    let mut sockets = SocketSet::new(&mut storage[..]);
    let h0 = sockets.add(s0);
    let h1 = sockets.add(s1);
    let h2 = sockets.add(s2);

    let dst = IpAddress::Ipv6(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 2));
    let _ = iface.poll(Instant::ZERO, &mut device, &mut sockets);
    while device.receive(Instant::ZERO).is_some() {
        device.release();
    }

    sockets
        .get_mut::<udp::Socket<'_>>(h0)
        .send_slice(b"a", (dst, 40202))
        .unwrap();
    sockets
        .get_mut::<udp::Socket<'_>>(h1)
        .send_slice(b"b", (dst, 40203))
        .unwrap();
    sockets
        .get_mut::<udp::Socket<'_>>(h2)
        .send_slice(b"c", (dst, 40204))
        .unwrap();

    let t = Instant::from_micros(1_000);
    let _ = iface.poll(t, &mut device, &mut sockets);
    assert!(
        device.receive(t).is_none(),
        "no datagram can leave while source IPv6 address is tentative"
    );
    let wake = iface.poll_at(t, &sockets);
    assert!(
        wake.is_none_or(|w| w > t),
        "poll_at must not ask for an immediate re-wake after all queued sockets are blocked by DAD, got {wake:?} (lower wake {}, transport wake {}, deferred rows {:?})",
        iface.stack.lower_wake(),
        sockets.wake(),
        [h0, h1, h2].map(|handle| sockets.get::<udp::Socket<'_>>(handle).row.deferred),
    );
}
