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

#[test]
fn ordinary_udp_bootstrap_exchange_allocates_nothing() {
    let server_mac = EthernetAddress([2, 0, 0, 0, 0, 1]);
    let client_mac = EthernetAddress([2, 0, 0, 0, 0, 2]);
    let server_ip = Ipv4Address::new(192, 0, 2, 1);
    let offered_ip = Ipv4Address::new(192, 0, 2, 2);
    let (mut client_dev, mut server_dev) = FixedPipe::pair();
    let mut server_iface = make_iface(server_mac, 101, &mut server_dev, Some(server_ip));
    let mut client_iface = make_iface(client_mac, 102, &mut client_dev, None);

    let (mut crxm, mut ctxm, mut srxm, mut stxm) = (
        [udp::PacketMetadata::EMPTY; 1],
        [udp::PacketMetadata::EMPTY; 1],
        [udp::PacketMetadata::EMPTY; 1],
        [udp::PacketMetadata::EMPTY; 1],
    );
    let (mut crx, mut ctx, mut srx, mut stx) = ([0; 64], [0; 64], [0; 64], [0; 64]);
    let mut client = udp::Socket::new(
        udp::PacketBuffer::new(&mut crxm[..], &mut crx[..]),
        udp::PacketBuffer::new(&mut ctxm[..], &mut ctx[..]),
    );
    let mut server = udp::Socket::new(
        udp::PacketBuffer::new(&mut srxm[..], &mut srx[..]),
        udp::PacketBuffer::new(&mut stxm[..], &mut stx[..]),
    );
    client.bind(68).unwrap();
    server.bind(67).unwrap();
    let mut client_storage = [SocketStorage::EMPTY];
    let mut server_storage = [SocketStorage::EMPTY];
    let mut client_set = SocketSet::new(&mut client_storage[..]);
    let mut server_set = SocketSet::new(&mut server_storage[..]);
    let client = client_set.add(client);
    let server = server_set.add(server);

    let ((), allocs) = count_allocations(|| {
        let now = Instant::from_millis(10);
        client_set.permit_ipv4_bootstrap(client).unwrap();
        client_set
            .get_mut::<udp::Socket<'_>>(client)
            .send_slice(
                b"discover",
                udp::UdpMetadata {
                    endpoint: IpEndpoint::new(IpAddress::Ipv4(Ipv4Address::BROADCAST), 67),
                    local_address: Some(IpAddress::Ipv4(Ipv4Address::UNSPECIFIED)),
                    meta: Default::default(),
                },
            )
            .unwrap();
        let _ = client_iface.poll(now, &mut client_dev, &mut client_set);
        let _ = server_iface.poll(now, &mut server_dev, &mut server_set);

        let responder = server_set.get_mut::<udp::Socket<'_>>(server);
        let (data, metadata) = responder.recv().unwrap();
        assert_eq!(data, b"discover");
        assert_eq!(
            metadata.endpoint.addr,
            IpAddress::Ipv4(Ipv4Address::UNSPECIFIED)
        );
        server_iface.learn_neighbour4(offered_ip, client_mac);
        responder
            .send_slice(b"offer", IpEndpoint::new(IpAddress::Ipv4(offered_ip), 68))
            .unwrap();
        let _ = server_iface.poll(now, &mut server_dev, &mut server_set);
        let _ = client_iface.poll(now, &mut client_dev, &mut client_set);

        let (data, meta) = client_set
            .get_mut::<udp::Socket<'_>>(client)
            .recv()
            .unwrap();
        assert_eq!(data, b"offer");
        assert_eq!(meta.local_address, Some(IpAddress::Ipv4(offered_ip)));
        client_set.end_ipv4_bootstrap(client);
    });

    assert_eq!(allocs, 0);
}
