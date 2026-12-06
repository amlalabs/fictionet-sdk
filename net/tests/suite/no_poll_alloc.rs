//! Polling and frame handling make zero heap allocations after construction.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_net::iface::{Interface, SocketSet, SocketStorage};
use fictionet_net::socket::{tcp, udp};
use fictionet_net::time::{Duration, Instant};
use fictionet_net::wire::{
    EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint, Ipv4Address,
};

use super::support::fixed_pipe::FixedPipe;

fn count_allocations<R>(f: impl FnOnce() -> R) -> (R, u64) {
    let before = crate::allocations_made();
    let out = f();
    let after = crate::allocations_made();
    (out, after - before)
}

fn make_iface(
    mac: EthernetAddress,
    seed: u64,
    dev: &mut FixedPipe,
    addr: Option<Ipv4Address>,
) -> Interface {
    let mut iface = Interface::new(
        super::config_of(HardwareAddress::Ethernet(mac), seed),
        dev,
        Instant::from_millis(0),
    );
    if let Some(ip) = addr {
        iface.update_ip_addrs(|a| {
            a.push(IpCidr::new(IpAddress::Ipv4(ip), 24)).unwrap();
        });
    }
    iface
}

#[test]
fn counting_allocator_measures_allocations() {
    let (_, allocs) = count_allocations(|| {
        let boxed = std::hint::black_box(Box::new([1u8; 64]));
        assert_eq!(boxed[0], 1);
    });
    assert!(allocs >= 1, "counting allocator must observe Box::new");
}

#[test]
fn poll_allocates_nothing_with_tcp_and_udp_traffic() {
    let server_mac = EthernetAddress([0x02, 0, 0, 0, 0, 0x11]);
    let client_mac = EthernetAddress([0x02, 0, 0, 0, 0, 0x12]);
    let server_ip = Ipv4Address::new(192, 0, 2, 1);
    let client_ip = Ipv4Address::new(192, 0, 2, 2);

    let (mut client_dev, mut server_dev) = FixedPipe::pair();
    let mut server_iface = make_iface(server_mac, 101, &mut server_dev, Some(server_ip));
    let mut client_iface = make_iface(client_mac, 102, &mut client_dev, Some(client_ip));

    let mut s_tcp_rx = [0u8; 2048];
    let mut s_tcp_tx = [0u8; 2048];
    let mut c_tcp_rx = [0u8; 2048];
    let mut c_tcp_tx = [0u8; 2048];

    let mut s_udp_rm = [udp::PacketMetadata::EMPTY; 4];
    let mut s_udp_rp = [0u8; 1024];
    let mut s_udp_tm = [udp::PacketMetadata::EMPTY; 4];
    let mut s_udp_tp = [0u8; 1024];
    let mut c_udp_rm = [udp::PacketMetadata::EMPTY; 4];
    let mut c_udp_rp = [0u8; 1024];
    let mut c_udp_tm = [udp::PacketMetadata::EMPTY; 4];
    let mut c_udp_tp = [0u8; 1024];

    let mut server_storage = [SocketStorage::EMPTY; 2];
    let mut server_set = SocketSet::new(&mut server_storage[..]);
    let s_tcp = server_set.add(tcp::Socket::new(
        tcp::SocketBuffer::new(&mut s_tcp_rx[..]),
        tcp::SocketBuffer::new(&mut s_tcp_tx[..]),
    ));
    let s_udp = server_set.add(udp::Socket::new(
        udp::PacketBuffer::new(&mut s_udp_rm[..], &mut s_udp_rp[..]),
        udp::PacketBuffer::new(&mut s_udp_tm[..], &mut s_udp_tp[..]),
    ));
    server_set
        .get_mut::<tcp::Socket<'_>>(s_tcp)
        .listen(8080)
        .unwrap();
    server_set
        .get_mut::<udp::Socket<'_>>(s_udp)
        .bind(9090)
        .unwrap();

    let mut client_storage = [SocketStorage::EMPTY; 2];
    let mut client_set = SocketSet::new(&mut client_storage[..]);
    let c_tcp = client_set.add(tcp::Socket::new(
        tcp::SocketBuffer::new(&mut c_tcp_rx[..]),
        tcp::SocketBuffer::new(&mut c_tcp_tx[..]),
    ));
    let c_udp = client_set.add(udp::Socket::new(
        udp::PacketBuffer::new(&mut c_udp_rm[..], &mut c_udp_rp[..]),
        udp::PacketBuffer::new(&mut c_udp_tm[..], &mut c_udp_tp[..]),
    ));
    client_set
        .get_mut::<udp::Socket<'_>>(c_udp)
        .bind(40_000)
        .unwrap();

    let ((), allocs) = count_allocations(|| {
        let mut now = Instant::from_millis(10);

        client_set
            .get_mut::<udp::Socket<'_>>(c_udp)
            .send_slice(
                b"udp-ping",
                IpEndpoint::new(IpAddress::Ipv4(server_ip), 9090),
            )
            .unwrap();
        client_set
            .get_mut::<tcp::Socket<'_>>(c_tcp)
            .connect(
                client_iface.context(),
                (IpAddress::Ipv4(server_ip), 8080),
                41_000,
            )
            .unwrap();

        let mut udp_echoed = false;
        let mut tcp_sent = false;
        let mut tcp_echoed = false;
        let mut scratch = [0u8; 64];

        for _ in 0..80 {
            let _ = client_iface.poll(now, &mut client_dev, &mut client_set);
            let _ = server_iface.poll(now, &mut server_dev, &mut server_set);
            let _ = client_iface.poll_at(now, &client_set);
            let _ = server_iface.poll_delay(now, &server_set);

            let su = server_set.get_mut::<udp::Socket<'_>>(s_udp);
            if let Ok((data, meta)) = su.recv() {
                let n = data.len();
                scratch[..n].copy_from_slice(data);
                su.send_slice(&scratch[..n], meta.endpoint).unwrap();
            }
            let cu = client_set.get_mut::<udp::Socket<'_>>(c_udp);
            if let Ok((data, _)) = cu.recv() {
                assert_eq!(data, b"udp-ping");
                udp_echoed = true;
            }

            let ct = client_set.get_mut::<tcp::Socket<'_>>(c_tcp);
            if !tcp_sent && ct.can_send() {
                ct.send_slice(b"tcp-ping").unwrap();
                tcp_sent = true;
            }
            let st = server_set.get_mut::<tcp::Socket<'_>>(s_tcp);
            if st.can_recv() {
                let n = st.recv_slice(&mut scratch).unwrap();
                st.send_slice(&scratch[..n]).unwrap();
            }
            let ct = client_set.get_mut::<tcp::Socket<'_>>(c_tcp);
            if ct.can_recv() {
                let n = ct.recv_slice(&mut scratch).unwrap();
                assert_eq!(&scratch[..n], b"tcp-ping");
                tcp_echoed = true;
                ct.close();
            }

            if udp_echoed && tcp_echoed {
                break;
            }
            now += Duration::from_millis(10);
        }

        assert!(udp_echoed, "UDP echo must complete");
        assert!(tcp_echoed, "TCP echo must complete");
    });

    assert_eq!(
        allocs, 0,
        "TCP/UDP polling must not allocate (allocs={allocs})"
    );
}

#[cfg(feature = "socket-dhcpv4")]
#[test]
fn poll_allocates_nothing_with_dhcp_lease() {
    use fictionet_engine_dhcp::server::{Authority, Param, Pool, Span};
    use fictionet_net::socket::dhcpv4::{Event as DhcpEvent, Socket as DhcpSocket};
    use fictionet_net::socket::dhcpv4_server::{Change, DhcpServer};

    use super::support::dhcp_fixture::{server_config, server_engine};

    const SERVER_MAC: EthernetAddress = EthernetAddress([0x02, 0, 0, 0, 0, 0x01]);
    const CLIENT_MAC: EthernetAddress = EthernetAddress([0x02, 0, 0, 0, 0, 0x02]);
    const SERVER_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 1);
    const LEASE_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 10);
    const VALUES: [u8; 12] = [255, 255, 255, 0, 192, 0, 2, 1, 192, 0, 2, 1];
    const EXPLICIT: [Param; 3] = [
        Param {
            code: 1,
            value: Span {
                start: 0,
                length: 4,
            },
        },
        Param {
            code: 3,
            value: Span {
                start: 4,
                length: 4,
            },
        },
        Param {
            code: 6,
            value: Span {
                start: 8,
                length: 4,
            },
        },
    ];

    let pools = [Pool {
        network: u32::from_be_bytes([192, 0, 2, 0]),
        mask: 0xffff_ff00,
        server_address: SERVER_IP.to_bits(),
        first: LEASE_IP.to_bits(),
        last: u32::from_be_bytes([192, 0, 2, 20]),
        authority: Authority::Extends,
        renewal_time: None,
        rebinding_time: None,
    }];
    let dhcp_engine = server_engine(server_config(&pools, &VALUES, &EXPLICIT));

    let (mut client_dev, mut server_dev) = FixedPipe::pair();
    let mut server_iface = make_iface(SERVER_MAC, 201, &mut server_dev, Some(SERVER_IP));
    let mut client_iface = make_iface(CLIENT_MAC, 202, &mut client_dev, None);

    let mut s_rm = [udp::PacketMetadata::EMPTY; 4];
    let mut s_rp = [0u8; 4 * 1500];
    let mut s_tm = [udp::PacketMetadata::EMPTY; 4];
    let mut s_tp = [0u8; 4 * 1500];
    let mut server_storage = [SocketStorage::EMPTY; 1];
    let mut server_set = SocketSet::new(&mut server_storage[..]);
    let s_dhcp_udp = server_set.add(udp::Socket::new(
        udp::PacketBuffer::new(&mut s_rm[..], &mut s_rp[..]),
        udp::PacketBuffer::new(&mut s_tm[..], &mut s_tp[..]),
    ));
    server_set
        .get_mut::<udp::Socket<'_>>(s_dhcp_udp)
        .bind(67)
        .unwrap();
    let mut dhcp_server = DhcpServer::new(dhcp_engine, s_dhcp_udp);

    let mut client_storage = [SocketStorage::EMPTY; 1];
    let mut client_set = SocketSet::new(&mut client_storage[..]);
    let c_dhcp = client_set.add(DhcpSocket::new());

    let ((), allocs) = count_allocations(|| {
        let mut now = Instant::from_millis(10);
        let mut leased = false;
        for _ in 0..400 {
            let _ = client_iface.poll(now, &mut client_dev, &mut client_set);
            let _ = server_iface.poll(now, &mut server_dev, &mut server_set);
            let mut store = |_change: Change<'_>| {};
            dhcp_server.poll(now, &mut server_iface, &mut server_set, &mut store);
            let _ = server_iface.poll(now, &mut server_dev, &mut server_set);
            let _ = client_iface.poll(now, &mut client_dev, &mut client_set);
            let _ = client_iface.poll_at(now, &client_set);
            let _ = server_iface.poll_delay(now, &server_set);

            if let Some(DhcpEvent::Configured(cfg)) =
                client_set.get_mut::<DhcpSocket<'_>>(c_dhcp).poll()
            {
                assert_eq!(cfg.address.address(), LEASE_IP);
                client_iface.update_ip_addrs(|a| {
                    a.clear();
                    a.push(IpCidr::from(cfg.address)).unwrap();
                });
                if let Some(router) = cfg.router {
                    client_iface
                        .routes_mut()
                        .add_default_ipv4_route(router)
                        .unwrap();
                }
                leased = true;
                break;
            }
            now += Duration::from_millis(100);
        }
        assert!(leased, "DHCPv4 lease must succeed");
    });

    assert_eq!(
        allocs, 0,
        "DHCPv4 polling must make zero heap allocations (allocs={allocs})"
    );
}

#[cfg(feature = "socket-dns")]
#[test]
fn poll_allocates_nothing_with_dns_queries() {
    use fictionet_engine_dns::responder::{Ask, Data, Limits};
    use fictionet_net::socket::dns::{DnsQuery, Socket as DnsSocket};
    use fictionet_net::socket::dns_server::{
        Buffers as DnsBuffers, Connection as DnsConn, DnsServer,
    };
    use fictionet_net::wire::DnsQueryType;

    use super::support::dns_fixture::{server as new_dns_server, soa_rdata, wire_name};

    const SERVER_MAC: EthernetAddress = EthernetAddress([0x02, 0, 0, 0, 0, 0x05]);
    const CLIENT_MAC: EthernetAddress = EthernetAddress([0x02, 0, 0, 0, 0, 0x06]);
    const SERVER_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 1);
    const CLIENT_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 10);
    const ANSWER_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 55);

    let mut dns_engine = new_dns_server(
        &Limits {
            zones: 2,
            records: 16,
            blocked: 2,
            octets: 1024,
            reply_records: 16,
        },
        1232,
    );
    let origin = wire_name("example.");
    let ns1 = wire_name("ns1.example.");
    let zone = dns_engine
        .add_zone(
            &origin,
            1,
            3600,
            &soa_rdata("ns1.example."),
            Data {
                owner: &origin,
                kind: 2,
                ttl: 3600,
                data: &ns1,
            },
        )
        .unwrap();
    dns_engine
        .add_record(
            zone,
            Data {
                owner: &wire_name("host.example."),
                kind: 1,
                ttl: 300,
                data: &ANSWER_IP.octets(),
            },
        )
        .unwrap();

    let (mut client_dev, mut server_dev) = FixedPipe::pair();
    let mut server_iface = make_iface(SERVER_MAC, 211, &mut server_dev, Some(SERVER_IP));
    let mut client_iface = make_iface(CLIENT_MAC, 212, &mut client_dev, Some(CLIENT_IP));

    let mut s_rm = [udp::PacketMetadata::EMPTY; 4];
    let mut s_rp = [0u8; 4 * 1500];
    let mut s_tm = [udp::PacketMetadata::EMPTY; 4];
    let mut s_tp = [0u8; 4 * 1500];
    let mut server_storage = [SocketStorage::EMPTY; 1];
    let mut server_set = SocketSet::new(&mut server_storage[..]);
    let s_dns_udp = server_set.add(udp::Socket::new(
        udp::PacketBuffer::new(&mut s_rm[..], &mut s_rp[..]),
        udp::PacketBuffer::new(&mut s_tm[..], &mut s_tp[..]),
    ));
    server_set
        .get_mut::<udp::Socket<'_>>(s_dns_udp)
        .bind(53)
        .unwrap();
    let mut dns_conns: [DnsConn<'_>; 0] = [];
    let mut dns_server = DnsServer::new(dns_engine, 53, s_dns_udp, &mut dns_conns[..]);
    let mut dns_datagram = vec![0u8; 4096];
    let mut dns_reply = vec![0u8; 4096];
    let mut dns_bufs = DnsBuffers {
        datagram: &mut dns_datagram,
        reply: &mut dns_reply,
    };

    let mut dns_slots: [Option<DnsQuery>; 4] = [const { None }; 4];
    let mut client_storage = [SocketStorage::EMPTY; 1];
    let mut client_set = SocketSet::new(&mut client_storage[..]);
    let c_dns = client_set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER_IP)],
        &mut dns_slots[..],
    ));

    let ((), allocs) = count_allocations(|| {
        let mut now = Instant::from_millis(10);
        let mut step =
            |client_iface: &mut Interface, client_set: &mut SocketSet<'_>, t: Instant| {
                let _ = client_iface.poll(t, &mut client_dev, client_set);
                let _ = server_iface.poll(t, &mut server_dev, &mut server_set);
                let _ = dns_server.poll(
                    t,
                    server_iface.ip_addrs(),
                    &mut server_set,
                    &mut dns_bufs,
                    Ask::Never,
                );
                let _ = server_iface.poll(t, &mut server_dev, &mut server_set);
                let _ = client_iface.poll(t, &mut client_dev, client_set);
                let _ = client_iface.poll_at(t, client_set);
                let _ = server_iface.poll_delay(t, &server_set);
            };

        // Resolve two concurrent queries.
        let q1 = client_set
            .get_mut::<DnsSocket<'_>>(c_dns)
            .start_query(client_iface.context(), "host.example", DnsQueryType::A)
            .unwrap();
        let q2 = client_set
            .get_mut::<DnsSocket<'_>>(c_dns)
            .start_query(client_iface.context(), "host.example", DnsQueryType::A)
            .unwrap();
        let (mut r1, mut r2) = (false, false);
        for _ in 0..80 {
            step(&mut client_iface, &mut client_set, now);
            let dns = client_set.get_mut::<DnsSocket<'_>>(c_dns);
            if !r1 && let Ok(addrs) = dns.get_query_result(q1) {
                assert_eq!(addrs.as_slice(), &[IpAddress::Ipv4(ANSWER_IP)]);
                r1 = true;
            }
            if !r2 && let Ok(addrs) = dns.get_query_result(q2) {
                assert_eq!(addrs.as_slice(), &[IpAddress::Ipv4(ANSWER_IP)]);
                r2 = true;
            }
            if r1 && r2 {
                break;
            }
            now += Duration::from_millis(20);
        }
        assert!(r1 && r2, "concurrent DNS queries must resolve");

        // Resolve a follow-up query reusing the completed slots.
        let q3 = client_set
            .get_mut::<DnsSocket<'_>>(c_dns)
            .start_query(client_iface.context(), "host.example", DnsQueryType::A)
            .unwrap();
        let mut r3 = false;
        for _ in 0..80 {
            step(&mut client_iface, &mut client_set, now);
            if let Ok(addrs) = client_set
                .get_mut::<DnsSocket<'_>>(c_dns)
                .get_query_result(q3)
            {
                assert_eq!(addrs.as_slice(), &[IpAddress::Ipv4(ANSWER_IP)]);
                r3 = true;
                break;
            }
            now += Duration::from_millis(20);
        }
        assert!(r3, "follow-up DNS query must resolve");
    });

    assert_eq!(
        allocs, 0,
        "DNS polling must make zero heap allocations (allocs={allocs})"
    );
}

#[cfg(feature = "socket-dhcpv4")]
#[test]
fn poll_allocates_nothing_with_refused_dhcp_parameter_request_list() {
    use fictionet_net::phy::{Device, RxToken};
    use fictionet_net::socket::dhcpv4::Socket as DhcpSocket;
    use fictionet_proto_dhcp::dhcp;

    let long_list = [1u8; 400];
    let lease_overflow_list = [1u8; 270];
    let refused_cases: [(&[u8], Option<Duration>); 5] = [
        (&[0], None),
        (&[], None),
        (&[51], None),
        (&long_list, None),
        (&lease_overflow_list, Some(Duration::from_secs(3600))),
    ];

    for (case_idx, (refused, max_lease)) in refused_cases.iter().enumerate() {
        let client_mac = EthernetAddress([0x02, 0, 0, 0, 0x20, (case_idx + 1) as u8]);
        let (mut client_dev, mut peer_dev) = FixedPipe::pair();
        let mut client_iface = make_iface(client_mac, 300 + case_idx as u64, &mut client_dev, None);

        let mut client_storage = [SocketStorage::EMPTY];
        let mut client_set = SocketSet::new(&mut client_storage[..]);
        let mut dhcp_sock = DhcpSocket::new();
        dhcp_sock.set_max_lease_duration(*max_lease);
        dhcp_sock.set_parameter_request_list(refused);
        let _ = client_set.add(dhcp_sock);

        let (saw_fallback_discover, allocs) = count_allocations(|| {
            let mut now = Instant::from_millis(0);
            let mut saw_fallback = false;
            for _ in 0..20 {
                let _ = client_iface.poll(now, &mut client_dev, &mut client_set);
                while let Some((rx, _)) = peer_dev.receive(now) {
                    rx.consume(|frame| {
                        // 14-octet Ethernet + 20-octet IPv4 + 8-octet UDP header.
                        if let Some(payload) = frame.get(42..)
                            && let Ok(msg) = dhcp::decode(payload)
                            && msg.kind == dhcp::MessageType::Discover
                        {
                            let mut opt_buf = [0u8; 32];
                            if let dhcp::Value::Held(n) =
                                dhcp::option(payload, msg.overload, 55, &mut opt_buf)
                            {
                                assert_eq!(
                                    &opt_buf[..n],
                                    &[1, 3, 6],
                                    "refused list must fall back to [1, 3, 6]"
                                );
                                saw_fallback = true;
                            }
                        }
                    });
                }
                now = client_iface
                    .poll_at(now, &client_set)
                    .filter(|&next| next > now)
                    .unwrap_or_else(|| now + Duration::from_millis(500));
            }
            saw_fallback
        });

        assert!(
            saw_fallback_discover,
            "refused parameter request list case {case_idx} must still send fallback DISCOVER"
        );
        assert_eq!(
            allocs, 0,
            "refused parameter request list case {case_idx} must not allocate on poll (allocs={allocs})"
        );
    }
}
