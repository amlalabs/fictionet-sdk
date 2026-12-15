//! Polling and frame handling make zero heap allocations after construction.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::Address;
use fictionet_layer_udp::MIN_RECEIVE_BUFFER;
use fictionet_net::iface::Interface;
use fictionet_net::socket::udp::UdpTo;
use fictionet_net::socket::udp_to;
use fictionet_net::time::{Duration, Instant};
use fictionet_net::wire::{
    EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint, Ipv4Address,
};

use super::memory::{Memory, acquiring_set, layout, sized};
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
    )
    .unwrap();
    if let Some(ip) = addr {
        iface
            .update_ip_addrs(|a| {
                a.push(IpCidr::new(IpAddress::Ipv4(ip), 24).unwrap())
                    .unwrap();
            })
            .unwrap();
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

    // TCP buffers of 2048 octets; UDP queues of 4 datagrams and the
    // least octets a UDP queue may hold.
    let server_cfg = sized(1, 1, 2048, 1, 4, MIN_RECEIVE_BUFFER);
    let client_cfg = sized(2, 1, 2048, 1, 4, MIN_RECEIVE_BUFFER);
    let mut server_memory = Memory::new(&layout(&server_cfg));
    let mut client_memory = Memory::new(&layout(&client_cfg));
    let mut server_set = acquiring_set(&server_cfg, &mut server_memory, &server_iface);
    let mut client_set = acquiring_set(&client_cfg, &mut client_memory, &client_iface);
    let s_tcp = server_set.add_tcp().unwrap();
    let s_udp = server_set.add_udp().unwrap();
    server_set.tcp_mut().listen(s_tcp, 8080.into()).unwrap();
    server_set.udp_mut().bind(s_udp, 9090.into()).unwrap();
    let c_tcp = client_set.add_tcp().unwrap();
    let c_udp = client_set.add_udp().unwrap();
    client_set.udp_mut().bind(c_udp, 40_000.into()).unwrap();

    let ((), allocs) = count_allocations(|| {
        let mut now = Instant::from_millis(10);

        client_set
            .udp_mut()
            .send_slice(
                c_udp,
                b"udp-ping",
                &IpEndpoint::new(IpAddress::Ipv4(server_ip), 9090).into(),
            )
            .unwrap();
        client_set
            .tcp_mut()
            .connect(
                c_tcp,
                client_iface.context(),
                IpEndpoint::new(IpAddress::Ipv4(server_ip), 8080).into(),
                41_000.into(),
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

            let su = server_set.udp_mut();
            if let Ok((data, meta)) = su.recv(s_udp) {
                let n = data.len();
                scratch[..n].copy_from_slice(data);
                let back = UdpTo::from(IpEndpoint::from(meta.remote));
                su.send_slice(s_udp, &scratch[..n], &back).unwrap();
            }
            if let Ok((data, _)) = client_set.udp_mut().recv(c_udp) {
                assert_eq!(data, b"udp-ping");
                udp_echoed = true;
            }

            let ct = client_set.tcp_mut();
            if !tcp_sent && ct.status(c_tcp).unwrap().can_send {
                ct.send_slice(c_tcp, b"tcp-ping").unwrap();
                tcp_sent = true;
            }
            let st = server_set.tcp_mut();
            if st.status(s_tcp).unwrap().can_recv {
                let n = st.recv_slice(s_tcp, &mut scratch).unwrap();
                st.send_slice(s_tcp, &scratch[..n]).unwrap();
            }
            let ct = client_set.tcp_mut();
            if ct.status(c_tcp).unwrap().can_recv {
                let n = ct.recv_slice(c_tcp, &mut scratch).unwrap();
                assert_eq!(&scratch[..n], b"tcp-ping");
                tcp_echoed = true;
                ct.close(c_tcp).unwrap();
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

    // Queues of one datagram and the least octets a UDP queue may hold.
    let client_cfg = sized(3, 0, 2048, 1, 1, MIN_RECEIVE_BUFFER);
    let server_cfg = sized(4, 0, 2048, 1, 1, MIN_RECEIVE_BUFFER);
    let mut client_memory = Memory::new(&layout(&client_cfg));
    let mut server_memory = Memory::new(&layout(&server_cfg));
    let mut client_set = acquiring_set(&client_cfg, &mut client_memory, &client_iface);
    let mut server_set = acquiring_set(&server_cfg, &mut server_memory, &server_iface);
    let client = client_set.add_udp().unwrap();
    let server = server_set.add_udp().unwrap();
    client_set.udp_mut().bind(client, 68.into()).unwrap();
    server_set.udp_mut().bind(server, 67.into()).unwrap();

    let ((), allocs) = count_allocations(|| {
        let now = Instant::from_millis(10);
        client_set.permit_ipv4_bootstrap(client).unwrap();
        let to = udp_to(
            IpEndpoint::new(IpAddress::Ipv4(Ipv4Address::BROADCAST), 67),
            Some(IpAddress::Ipv4(Ipv4Address::UNSPECIFIED)),
        );
        client_set
            .udp_mut()
            .send_slice(client, b"discover", &to)
            .unwrap();
        let _ = client_iface.poll(now, &mut client_dev, &mut client_set);
        let _ = server_iface.poll(now, &mut server_dev, &mut server_set);

        let responder = server_set.udp_mut();
        let (data, metadata) = responder.recv(server).unwrap();
        assert_eq!(data, b"discover");
        assert_eq!(
            IpEndpoint::from(metadata.remote).addr,
            IpAddress::Ipv4(Ipv4Address::UNSPECIFIED)
        );
        server_iface.learn_neighbour4(offered_ip, client_mac);
        let to = IpEndpoint::new(IpAddress::Ipv4(offered_ip), 68).into();
        responder.send_slice(server, b"offer", &to).unwrap();
        let _ = server_iface.poll(now, &mut server_dev, &mut server_set);
        let _ = client_iface.poll(now, &mut client_dev, &mut client_set);

        let (data, meta) = client_set.udp_mut().recv(client).unwrap();
        assert_eq!(data, b"offer");
        assert_eq!(meta.local, Some(Address::V4(offered_ip.octets())));
        client_set.end_ipv4_bootstrap(client).unwrap();
    });

    assert_eq!(allocs, 0);
}
