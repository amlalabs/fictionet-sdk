//! Polling and frame handling make zero heap allocations after construction.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_layer_udp::MIN_RECEIVE_BUFFER;
use fictionet_net::time::{Duration, Instant};
use fictionet_net::wire::{
    EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint, Ipv4Address,
};
use fictionet_net::{AcquiringBorrowedNet, Limits, Net};

use super::memory::{Memory, net_sized};
use super::support::fixed_pipe::FixedPipe;

fn count_allocations<R>(f: impl FnOnce() -> R) -> (R, u64) {
    let before = crate::allocations_made();
    let out = f();
    let after = crate::allocations_made();
    (out, after - before)
}

/// A network on `memory` holding `limits`, whose UDP sockets may acquire
/// IPv4, at `addr`/24 when given; its UDP ports drawn from `[udp; 32]`.
fn make_net<'a>(
    mac: EthernetAddress,
    seed: u64,
    udp: u8,
    memory: &'a mut Memory<'a>,
    limits: Limits,
    dev: &mut FixedPipe,
    addr: Option<Ipv4Address>,
) -> AcquiringBorrowedNet<'a> {
    let mut net = Net::builder(super::net_config_of(
        HardwareAddress::Ethernet(mac),
        seed,
        udp,
    ))
    .limits(limits)
    .acquiring()
    .build_in(memory.arenas(), dev, Instant::from_millis(0))
    .unwrap();
    if let Some(ip) = addr {
        net.iface_mut()
            .update_ip_addrs(|a| {
                a.push(IpCidr::new(IpAddress::Ipv4(ip), 24).unwrap())
                    .unwrap();
            })
            .unwrap();
    }
    net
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

    // TCP buffers of 2048 octets; UDP queues of 4 datagrams and the
    // least octets a UDP queue may hold.
    let server_limits = net_sized(1, 2048, 1, 4, MIN_RECEIVE_BUFFER);
    let client_limits = net_sized(1, 2048, 1, 4, MIN_RECEIVE_BUFFER);
    let mut server_memory = Memory::new(&server_limits.layout().unwrap());
    let mut client_memory = Memory::new(&client_limits.layout().unwrap());
    let mut server = make_net(
        server_mac,
        101,
        1,
        &mut server_memory,
        server_limits,
        &mut server_dev,
        Some(server_ip),
    );
    let mut client = make_net(
        client_mac,
        102,
        2,
        &mut client_memory,
        client_limits,
        &mut client_dev,
        Some(client_ip),
    );
    let mut listener = server.listen(8080).unwrap();
    let s_udp = server.bind_udp(9090).unwrap();
    let c_udp = client.bind_udp(40_000).unwrap();

    let ((), allocs) = count_allocations(|| {
        let mut now = Instant::from_millis(10);

        client
            .udp_mut(&c_udp)
            .send_to(b"udp-ping", (IpAddress::Ipv4(server_ip), 9090))
            .unwrap();
        let c_tcp = client
            .connect(IpEndpoint::new(IpAddress::Ipv4(server_ip), 8080), 41_000)
            .unwrap();
        let mut s_tcp = None;

        let mut udp_echoed = false;
        let mut tcp_sent = false;
        let mut tcp_echoed = false;
        let mut scratch = [0u8; 64];

        for _ in 0..80 {
            let _ = client.poll(now, &mut client_dev);
            let _ = server.poll(now, &mut server_dev);
            let _ = client.poll_at(now);
            let _ = server.poll_delay(now);

            let mut su = server.udp_mut(&s_udp);
            if let Ok((n, meta)) = su.recv_from(&mut scratch) {
                su.send_to(&scratch[..n], meta.endpoint()).unwrap();
            }
            if let Ok(data) = client
                .udp_mut(&c_udp)
                .recv_from_with(|data, _| data == b"udp-ping")
            {
                assert!(data);
                udp_echoed = true;
            }

            let mut ct = client.tcp_mut(&c_tcp);
            if !tcp_sent && ct.status().unwrap().can_send {
                ct.send(b"tcp-ping").unwrap();
                tcp_sent = true;
            }
            if s_tcp.is_none() {
                s_tcp = server.accept(&mut listener).unwrap();
            }
            if let Some(s_tcp) = &s_tcp {
                let mut st = server.tcp_mut(s_tcp);
                if st.status().unwrap().can_recv {
                    let n = st.recv(&mut scratch).unwrap();
                    st.send(&scratch[..n]).unwrap();
                }
            }
            let mut ct = client.tcp_mut(&c_tcp);
            if ct.status().unwrap().can_recv {
                let n = ct.recv(&mut scratch).unwrap();
                assert_eq!(&scratch[..n], b"tcp-ping");
                tcp_echoed = true;
                ct.shutdown().unwrap();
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

    // Queues of one datagram and the least octets a UDP queue may hold.
    let client_limits = net_sized(0, 2048, 1, 1, MIN_RECEIVE_BUFFER);
    let server_limits = net_sized(0, 2048, 1, 1, MIN_RECEIVE_BUFFER);
    let mut client_memory = Memory::new(&client_limits.layout().unwrap());
    let mut server_memory = Memory::new(&server_limits.layout().unwrap());
    let mut server_net = make_net(
        server_mac,
        101,
        4,
        &mut server_memory,
        server_limits,
        &mut server_dev,
        Some(server_ip),
    );
    let mut client_net = make_net(
        client_mac,
        102,
        3,
        &mut client_memory,
        client_limits,
        &mut client_dev,
        None,
    );
    let client = client_net.bind_udp(68).unwrap();
    let server = server_net.bind_udp(67).unwrap();

    let ((), allocs) = count_allocations(|| {
        let now = Instant::from_millis(10);
        let client = client_net.start_bootstrap(client).unwrap();
        client_net.send_broadcast(&client, 67, b"discover").unwrap();
        let _ = client_net.poll(now, &mut client_dev);
        let _ = server_net.poll(now, &mut server_dev);

        let mut data = [0u8; 16];
        let (n, metadata) = server_net.udp_mut(&server).recv_from(&mut data).unwrap();
        assert_eq!(&data[..n], b"discover");
        assert_eq!(
            metadata.endpoint().addr,
            IpAddress::Ipv4(Ipv4Address::UNSPECIFIED)
        );
        server_net
            .iface_mut()
            .learn_neighbour4(offered_ip, client_mac);
        server_net
            .udp_mut(&server)
            .send_to(b"offer", (IpAddress::Ipv4(offered_ip), 68))
            .unwrap();
        let _ = server_net.poll(now, &mut server_dev);
        let _ = client_net.poll(now, &mut client_dev);

        let (n, meta) = client_net.udp_mut(&client).recv_from(&mut data).unwrap();
        assert_eq!(&data[..n], b"offer");
        assert_eq!(meta.local_address(), Some(IpAddress::Ipv4(offered_ip)));
        let _client = client_net.end_bootstrap(client).unwrap();
    });

    assert_eq!(allocs, 0);
}
