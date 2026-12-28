//! Integration tests joining `fictionet::net::Net` and `fictionet::wire::Network`
//! across two and three hosts through a simulated router.
//!
//! Uses only in-place socket calls (`reserve`/`commit`, `fill_buf`/`consume`,
//! `peek`, `recv_from_with`), never the copying socket methods.

use std::collections::VecDeque;
use std::{iter, mem};

use fictionet::net::error::{RecvError, SendError, UdpSendError};
use fictionet::net::phy::{Device, DeviceCapabilities, Medium};
use fictionet::net::socket::tcp::{State, TcpOptions};
use fictionet::net::socket::{Endpoint, LocalPort};
use fictionet::net::time::{Duration, Instant};
use fictionet::net::wire::{HardwareAddress, Ipv4Address, Ipv6Address};
use fictionet::net::{
    Error, Limits, Net, OwnedNet, Route, Secrets, TcpListener, TcpStream, UdpMetadata, UdpSocket,
};
use fictionet::wire::{
    Config as WireConfig, Dropped, Due, Lane, Link, Memory as WireMemory, Network, Node, Reason,
    Setup, Size, Tables,
};
use fictionet::{Address, Cidr, Time};

struct WorldMem;

impl WireMemory for WorldMem {
    type Packet = Vec<u8>;
    type Links = Vec<Link>;
    type Gateways = Vec<bool>;
    type Routes = Vec<(Cidr, usize)>;
    type Nodes = Vec<Node>;
    type Rows = Vec<Option<Due<Vec<u8>>>>;
    type Lanes = Vec<Lane<Self::Rows>>;
    type Order = Vec<usize>;
    type Places = Vec<Option<usize>>;
    type Times = Vec<Option<u128>>;
}

struct PortDev {
    rx: VecDeque<Vec<u8>>,
    tx: Vec<Vec<u8>>,
    current_rx: Vec<u8>,
    current_tx: Vec<u8>,
    mtu: usize,
}

impl PortDev {
    const fn new(mtu: usize) -> Self {
        Self {
            rx: VecDeque::new(),
            tx: Vec::new(),
            current_rx: Vec::new(),
            current_tx: Vec::new(),
            mtu,
        }
    }
}

impl Device for PortDev {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.current_rx = self.rx.pop_front()?;
        Some(&self.current_rx)
    }

    fn release(&mut self) {}

    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.current_tx = vec![0; len];
        Some(&mut self.current_tx)
    }

    fn send(&mut self) {
        let packet = mem::take(&mut self.current_tx);
        self.tx.push(packet);
    }

    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: self.mtu,
            loopback: false,
        }
    }
}

struct Host {
    port: usize,
    dev: PortDev,
    net: OwnedNet,
}

struct World {
    wire: Network<WorldMem>,
    hosts: Vec<Host>,
    now_ms: u64,
    dropped: Vec<(usize, Reason, Vec<u8>)>,
}

impl World {
    fn new(wire_cfg: WireConfig<WorldMem>, hosts: Vec<Host>) -> Self {
        let ports = wire_cfg.ports();
        let tables = Tables {
            lanes: (0..ports)
                .map(|port| {
                    let holds = wire_cfg.link(port).unwrap().holds;
                    Lane::new((0..holds).map(|_| None).collect())
                })
                .collect(),
            order: vec![0; ports],
            places: vec![None; ports],
            times: vec![None; ports],
        };
        let wire = Network::new(wire_cfg, tables).expect("valid router tables");
        Self {
            wire,
            hosts,
            now_ms: 0,
            dropped: Vec::new(),
        }
    }

    fn assert_conservation(&self) {
        let d = self.wire.drops();
        let total = self.wire.delivered() + d.malformed + d.unrouted + d.full + self.wire.held();
        assert_eq!(
            self.wire.taken(),
            total,
            "router packet conservation failed"
        );
    }

    fn poll_host(&mut self, idx: usize) {
        let now = Time(self.now_ms);
        let instant = Instant::from_millis(self.now_ms as i64);
        let port = self.hosts[idx].port;

        let mut empty = iter::empty();
        let (attached, _) = self.wire.at(port).step(now, &mut empty, &mut |_| {});
        assert!(attached, "host port {port} must be attached");
        while let Some(deliv) = self.wire.at(port).delivery() {
            self.hosts[idx].dev.rx.push_back(deliv.packet);
        }

        let host = &mut self.hosts[idx];
        let _ = host.net.poll(instant, &mut host.dev);
        let outgoing = mem::take(&mut host.dev.tx);
        if !outgoing.is_empty() {
            let mut out = outgoing.into_iter();
            let dropped = &mut self.dropped;
            let (attached, _) = self.wire.at(port).step(now, &mut out, &mut |note: Dropped<
                Vec<u8>,
            >| {
                dropped.push((port, note.reason, note.packet));
            });
            assert!(attached, "host port {port} must be attached");
            assert_eq!(out.len(), 0, "router refused outgoing packets");
        }
        self.assert_conservation();
    }

    fn tick(&mut self, step_ms: u64) {
        self.now_ms += step_ms;
        for idx in 0..self.hosts.len() {
            self.poll_host(idx);
        }
    }

    fn tick_only(&mut self, idx: usize, step_ms: u64) {
        self.now_ms += step_ms;
        self.poll_host(idx);
    }

    /// Ticks until `listener` accepts and `client` reports `may_send`, returning
    /// the accepted stream and elapsed milliseconds until `may_send`.
    fn accept_established(
        &mut self,
        hosts: (usize, usize),
        client: &TcpStream,
        listener: &mut TcpListener,
        ticks: usize,
        step_ms: u64,
        label: &str,
    ) -> (TcpStream, u64) {
        let (client_host, server_host) = hosts;
        let start_ms = self.now_ms;
        let mut server = None;
        let mut established_ms = None;
        for step in 0..=ticks {
            if server.is_none() {
                server = self.hosts[server_host].net.accept(listener).unwrap();
            }
            if established_ms.is_none()
                && self.hosts[client_host]
                    .net
                    .tcp(client)
                    .status()
                    .unwrap()
                    .may_send
            {
                established_ms = Some(self.now_ms - start_ms);
            }
            match (server.take(), established_ms) {
                (Some(stream), Some(elapsed)) => return (stream, elapsed),
                (maybe_server, _) => server = maybe_server,
            }
            if step < ticks {
                self.tick(step_ms);
            }
        }
        let elapsed = self.now_ms - start_ms;
        assert!(
            server.is_some(),
            "{label}: server did not accept within {ticks} ticks ({elapsed} ms)"
        );
        panic!("{label}: client did not reach may_send within {ticks} ticks ({elapsed} ms)");
    }
}

const fn core_v4(a: u8, b: u8, c: u8, d: u8) -> Address {
    Address::v4(u32::from_be_bytes([a, b, c, d]))
}

fn core_v6(segs: [u16; 8]) -> Address {
    let mut octets = [0u8; 16];
    for (i, s) in segs.iter().enumerate() {
        octets[i * 2..i * 2 + 2].copy_from_slice(&s.to_be_bytes());
    }
    Address::v6(u128::from_be_bytes(octets))
}

fn pfx(addr: Address, len: u8) -> Cidr {
    Cidr::new(addr, len).expect("valid prefix")
}

fn wire_config(ports: usize, v4_routes: usize, v6_routes: usize) -> WireConfig<WorldMem> {
    let size = Size::of(ports, v4_routes, v6_routes).expect("valid wire size");
    WireConfig::new(Setup {
        links: vec![Link { delay: 0, holds: 0 }; size.ports],
        gateways: vec![false; size.ports],
        routes: vec![(pfx(core_v4(0, 0, 0, 0), 0), 0); size.routes],
        v4: vec![Node::LEAF; size.v4_nodes],
        v6: vec![Node::LEAF; size.v6_nodes],
    })
    .expect("valid wire config")
}

fn default_v4_route(router: Ipv4Address) -> Route {
    Route {
        cidr: Cidr::new(Address::V4([0, 0, 0, 0]), 0).unwrap(),
        via_router: Address::from(router),
        preferred_until: None,
        expires_at: None,
    }
}

fn default_v6_route(router: Ipv6Address) -> Route {
    Route {
        cidr: Cidr::new(Address::from(Ipv6Address::new(0, 0, 0, 0, 0, 0, 0, 0)), 0).unwrap(),
        via_router: Address::from(router),
        preferred_until: None,
        expires_at: None,
    }
}

fn make_dual_host(port: usize, id: u8, seed: u8, extra_routes: &[Route]) -> Host {
    let mut dev = PortDev::new(1500);
    let secrets = Secrets {
        tcp_sequence_numbers: [seed; 32],
        tcp_ports: [seed.wrapping_add(1); 32],
        udp_ports: [seed.wrapping_add(4); 32],
        ipv4_identifications: [seed.wrapping_add(4); 32],
        neighbor_times: [seed.wrapping_add(2); 32],
        duplicate_address_nonces: [seed.wrapping_add(3); 32],
    };
    let limits = Limits::new()
        .tcp_sockets(6)
        .tcp_receive_bytes(4096)
        .tcp_send_bytes(4096)
        .udp_sockets(4)
        .udp_datagrams(8)
        .udp_queue_bytes(2048);
    let mut net = Net::builder(HardwareAddress::Ip, secrets, limits)
        .build(&mut dev, Instant::ZERO)
        .expect("build net");
    let cidrs = [
        Cidr::new(Address::V4([10, id, 0, id]), 24).unwrap(),
        Cidr::new(
            Address::from(Ipv6Address::new(
                0xfd00,
                u16::from(id),
                0,
                0,
                0,
                0,
                0,
                u16::from(id),
            )),
            64,
        )
        .unwrap(),
    ];
    let mut routes = vec![
        default_v4_route(Ipv4Address::new(10, id, 0, 254)),
        default_v6_route(Ipv6Address::new(0xfd00, u16::from(id), 0, 0, 0, 0, 0, 0xfe)),
    ];
    routes.extend_from_slice(extra_routes);
    net.set_ip_addrs(&cidrs).expect("set ip addrs");
    net.set_routes(&routes).expect("set routes");
    Host { port, dev, net }
}

/// Sends as much of `data` as fits using strictly in-place `reserve` + `commit`.
fn tcp_send_in_place(
    net: &mut OwnedNet,
    stream: &TcpStream,
    data: &[u8],
) -> Result<usize, SendError> {
    if data.is_empty() {
        return Ok(0);
    }
    let written = {
        let mut tcp = net.tcp_mut(stream);
        match tcp.reserve() {
            Ok(room) => {
                let n = room.len().min(data.len());
                room[..n].copy_from_slice(&data[..n]);
                n
            }
            Err(SendError::WouldBlock) => return Ok(0),
            Err(e) => return Err(e),
        }
    };
    net.tcp_mut(stream).commit(written)?;
    Ok(written)
}

/// Receives all currently readable bytes using strictly in-place `fill_buf` + `consume`.
fn tcp_recv_in_place(
    net: &mut OwnedNet,
    stream: &TcpStream,
    out: &mut Vec<u8>,
) -> Result<usize, RecvError> {
    let mut total = 0;
    loop {
        let chunk_len = {
            let tcp = net.tcp(stream);
            match tcp.fill_buf() {
                Ok([]) | Err(RecvError::WouldBlock) => break,
                Ok(ready) => {
                    out.extend_from_slice(ready);
                    ready.len()
                }
                Err(e) => {
                    if total > 0 {
                        return Ok(total);
                    }
                    return Err(e);
                }
            }
        };
        net.tcp_mut(stream).consume(chunk_len)?;
        total += chunk_len;
    }
    Ok(total)
}

/// Queues one UDP datagram using strictly in-place `reserve` + `commit`.
fn udp_send_in_place(
    net: &mut OwnedNet,
    sock: &UdpSocket,
    dst: impl Into<UdpMetadata>,
    data: &[u8],
) -> Result<(), UdpSendError> {
    {
        let mut udp = net.udp_mut(sock);
        let room = udp.reserve(data.len(), dst)?;
        room.copy_from_slice(data);
    }
    net.udp_mut(sock).commit()
}

/// Receives one UDP datagram using strictly in-place `peek` + `recv_from_with`.
fn udp_recv_in_place(
    net: &mut OwnedNet,
    sock: &UdpSocket,
) -> Result<(Vec<u8>, UdpMetadata), Error> {
    let peeked = {
        let udp = net.udp(sock);
        let (bytes, meta) = udp.peek()?;
        (bytes.to_vec(), meta)
    };
    let taken = net
        .udp_mut(sock)
        .recv_from_with(|bytes, meta| (bytes.to_vec(), meta))?;
    assert_eq!(peeked, taken, "peek and in-place recv must agree");
    Ok(taken)
}

fn two_host_world(link_a: Link, link_b: Link) -> World {
    let mut wcfg = wire_config(2, 2, 2);
    let pa = wcfg.attach(link_a).unwrap();
    let pb = wcfg.attach(link_b).unwrap();
    assert!(wcfg.route(pfx(core_v4(10, 1, 0, 0), 24), pa));
    assert!(wcfg.route(pfx(core_v4(10, 2, 0, 0), 24), pb));
    assert!(wcfg.route(pfx(core_v6([0xfd00, 1, 0, 0, 0, 0, 0, 0]), 64), pa));
    assert!(wcfg.route(pfx(core_v6([0xfd00, 2, 0, 0, 0, 0, 0, 0]), 64), pb));

    let ha = make_dual_host(pa, 1, 10, &[]);
    let hb = make_dual_host(pb, 2, 20, &[]);
    let mut world = World::new(wcfg, vec![ha, hb]);
    world.tick(1);
    world
}

fn drive_tcp_echo(
    world: &mut World,
    client_host: usize,
    server_host: usize,
    client: &TcpStream,
    server: &TcpStream,
    payload: &[u8],
) {
    const MAX_ITERS: usize = 400;
    let mut sent = 0usize;
    let mut echoed = Vec::new();
    let mut server_buf = Vec::new();
    let mut server_sent = 0usize;
    let mut completed = false;
    for _ in 0..MAX_ITERS {
        if sent < payload.len() {
            sent += tcp_send_in_place(&mut world.hosts[client_host].net, client, &payload[sent..])
                .unwrap();
        }
        world.tick(2);
        tcp_recv_in_place(&mut world.hosts[server_host].net, server, &mut server_buf)
            .expect("server TCP recv failed during echo");
        if server_sent < server_buf.len() {
            server_sent += tcp_send_in_place(
                &mut world.hosts[server_host].net,
                server,
                &server_buf[server_sent..],
            )
            .unwrap();
        }
        tcp_recv_in_place(&mut world.hosts[client_host].net, client, &mut echoed)
            .expect("client TCP recv failed during echo");
        if echoed.len() == payload.len() {
            completed = true;
            break;
        }
    }
    assert!(
        completed,
        "TCP echo did not finish in {MAX_ITERS} iterations: client sent {sent}/{}, \
         server received {}, server echoed {server_sent}, client received {}/{} bytes",
        payload.len(),
        server_buf.len(),
        echoed.len(),
        payload.len(),
    );
    assert_eq!(
        echoed,
        payload,
        "TCP echo payload mismatch (received {}/{} bytes)",
        echoed.len(),
        payload.len(),
    );
}

struct TwoHostCase<'a> {
    label: &'a str,
    src_a: Address,
    dst_b: Address,
    tcp_port: u16,
    udp_port_a: u16,
    udp_port_b: u16,
    payload_stride: usize,
    ping: &'a [u8],
    pong: &'a [u8],
}

fn run_two_hosts_tcp(world: &mut World, case: &TwoHostCase<'_>) {
    let mut listener = world.hosts[1].net.listen(case.tcp_port).unwrap();
    let client = world.hosts[0]
        .net
        .connect(Endpoint::new(case.dst_b, case.tcp_port), LocalPort::Any)
        .unwrap();
    let (server, _) = world.accept_established((0, 1), &client, &mut listener, 40, 2, case.label);

    let payload: Vec<u8> = (0..5000usize)
        .map(|i| ((i * case.payload_stride) % 251) as u8)
        .collect();
    drive_tcp_echo(world, 0, 1, &client, &server, &payload);

    world.hosts[0].net.tcp_mut(&client).shutdown().unwrap();
    let mut drain = Vec::new();
    let mut saw_finished = false;
    for _ in 0..40 {
        world.tick(2);
        match tcp_recv_in_place(&mut world.hosts[1].net, &server, &mut drain) {
            Ok(_) => {}
            Err(RecvError::Finished) => {
                saw_finished = true;
                break;
            }
            Err(e) => panic!("{} server recv after shutdown failed: {e:?}", case.label),
        }
    }
    assert!(
        drain.is_empty(),
        "{} unexpected extra bytes after shutdown: {}",
        case.label,
        drain.len()
    );
    assert!(
        saw_finished,
        "{} server must see Finished after client shutdown",
        case.label
    );
    world.hosts[0].net.close(client).unwrap();
    world.hosts[1].net.close(server).unwrap();
    world.hosts[1].net.close(listener).unwrap();
}

fn run_two_hosts_udp(world: &mut World, case: &TwoHostCase<'_>) {
    let ua = world.hosts[0].net.bind_udp(case.udp_port_a).unwrap();
    let ub = world.hosts[1].net.bind_udp(case.udp_port_b).unwrap();
    udp_send_in_place(
        &mut world.hosts[0].net,
        &ua,
        (case.dst_b, case.udp_port_b),
        case.ping,
    )
    .unwrap();
    for _ in 0..10 {
        world.tick(1);
    }
    let (req, meta) = udp_recv_in_place(&mut world.hosts[1].net, &ub).unwrap();
    assert_eq!(req, case.ping);
    assert_eq!(meta.endpoint(), Endpoint::new(case.src_a, case.udp_port_a));
    udp_send_in_place(&mut world.hosts[1].net, &ub, meta.endpoint(), case.pong).unwrap();
    for _ in 0..10 {
        world.tick(1);
    }
    let (rep, rep_meta) = udp_recv_in_place(&mut world.hosts[0].net, &ua).unwrap();
    assert_eq!(rep, case.pong);
    assert_eq!(
        rep_meta.endpoint(),
        Endpoint::new(case.dst_b, case.udp_port_b)
    );
    world.hosts[0].net.close(ua).unwrap();
    world.hosts[1].net.close(ub).unwrap();
}

fn run_two_hosts_through_router(case: &TwoHostCase<'_>) {
    let mut world = two_host_world(
        Link {
            delay: 0,
            holds: 32,
        },
        Link {
            delay: 0,
            holds: 32,
        },
    );
    run_two_hosts_tcp(&mut world, case);
    run_two_hosts_udp(&mut world, case);
    assert_eq!(
        world.wire.drops().full + world.wire.drops().unrouted + world.wire.drops().malformed,
        0
    );
}

#[test]
fn two_hosts_through_router_ipv4_tcp_and_udp() {
    run_two_hosts_through_router(&TwoHostCase {
        label: "IPv4 TCP",
        src_a: Address::V4([10, 1, 0, 1]),
        dst_b: Address::V4([10, 2, 0, 2]),
        tcp_port: 8080,
        udp_port_a: 5000,
        udp_port_b: 5001,
        payload_stride: 1,
        ping: b"ping-v4",
        pong: b"pong-v4",
    });
}

#[test]
fn two_hosts_through_router_ipv6_tcp_and_udp() {
    run_two_hosts_through_router(&TwoHostCase {
        label: "IPv6 TCP",
        src_a: Address::from(Ipv6Address::new(0xfd00, 1, 0, 0, 0, 0, 0, 1)),
        dst_b: Address::from(Ipv6Address::new(0xfd00, 2, 0, 0, 0, 0, 0, 2)),
        tcp_port: 8086,
        udp_port_a: 5060,
        udp_port_b: 5061,
        payload_stride: 7,
        ping: b"ping-v6",
        pong: b"pong-v6",
    });
}

fn three_host_world() -> World {
    let mut wcfg = wire_config(3, 3, 3);
    let link = Link {
        delay: 2,
        holds: 32,
    };
    let pa = wcfg.attach(link).unwrap();
    let pb = wcfg.attach(link).unwrap();
    let pc = wcfg.attach(link).unwrap();
    for (p, net_id) in [(pa, 1u8), (pb, 2), (pc, 3)] {
        assert!(wcfg.route(pfx(core_v4(10, net_id, 0, 0), 24), p));
        assert!(wcfg.route(
            pfx(core_v6([0xfd00, u16::from(net_id), 0, 0, 0, 0, 0, 0]), 64),
            p
        ));
    }
    let hosts = [(pa, 1u8, 10u8), (pb, 2, 20), (pc, 3, 30)]
        .into_iter()
        .map(|(port, id, seed)| make_dual_host(port, id, seed, &[]))
        .collect();
    let mut world = World::new(wcfg, hosts);
    world.tick(1);
    world
}

#[test]
fn three_hosts_through_router_ipv4_and_ipv6_tcp_and_udp() {
    let mut world = three_host_world();
    let b_v4 = Address::V4([10, 2, 0, 2]);
    let b_v6 = Address::from(Ipv6Address::new(0xfd00, 2, 0, 0, 0, 0, 0, 2));
    let c_v4 = Address::V4([10, 3, 0, 3]);
    let c_v6 = Address::from(Ipv6Address::new(0xfd00, 3, 0, 0, 0, 0, 0, 3));

    let mut lb = world.hosts[1].net.listen(7001).unwrap();
    let mut lc = world.hosts[2].net.listen(7002).unwrap();
    let ca_b = world.hosts[0]
        .net
        .connect(Endpoint::new(b_v4, 7001), LocalPort::Any)
        .unwrap();
    let ca_c = world.hosts[0]
        .net
        .connect(Endpoint::new(c_v6, 7002), LocalPort::Any)
        .unwrap();

    let ua = world.hosts[0].net.bind_udp(6100).unwrap();
    let ub = world.hosts[1].net.bind_udp(6101).unwrap();
    let uc = world.hosts[2].net.bind_udp(6102).unwrap();
    udp_send_in_place(&mut world.hosts[0].net, &ua, (b_v6, 6101), b"for-B-v6").unwrap();
    udp_send_in_place(&mut world.hosts[0].net, &ua, (c_v4, 6102), b"for-C-v4").unwrap();

    let (sb, _) = world.accept_established((0, 1), &ca_b, &mut lb, 60, 2, "B accepted A");
    let (sc, _) = world.accept_established((0, 2), &ca_c, &mut lc, 60, 2, "C accepted A");

    drive_tcp_echo(&mut world, 0, 1, &ca_b, &sb, b"stream-to-B-over-v4");
    drive_tcp_echo(&mut world, 0, 2, &ca_c, &sc, b"stream-to-C-over-v6");

    let (db, _) = udp_recv_in_place(&mut world.hosts[1].net, &ub).unwrap();
    let (dc, _) = udp_recv_in_place(&mut world.hosts[2].net, &uc).unwrap();
    assert_eq!(db, b"for-B-v6");
    assert_eq!(dc, b"for-C-v4");
    assert_eq!(
        udp_recv_in_place(&mut world.hosts[1].net, &ub).err(),
        Some(Error::WouldBlock)
    );
    assert_eq!(
        udp_recv_in_place(&mut world.hosts[2].net, &uc).err(),
        Some(Error::WouldBlock)
    );

    world.hosts[0].net.close(ca_b).unwrap();
    world.hosts[0].net.close(ca_c).unwrap();
    world.hosts[1].net.close(sb).unwrap();
    world.hosts[2].net.close(sc).unwrap();
    world.hosts[1].net.close(lb).unwrap();
    world.hosts[2].net.close(lc).unwrap();
    world.hosts[0].net.close(ua).unwrap();
    world.hosts[1].net.close(ub).unwrap();
    world.hosts[2].net.close(uc).unwrap();
}

struct DelayCase<'a> {
    udp_dst: Address,
    udp_port_a: u16,
    udp_port_b: u16,
    udp_msg: &'a [u8],
    tcp_dst: Address,
    tcp_port: u16,
    tcp_msg: &'a [u8],
    tcp_label: &'a str,
}

fn run_delayed_udp_and_tcp(world: &mut World, case: &DelayCase<'_>) {
    let ua = world.hosts[0].net.bind_udp(case.udp_port_a).unwrap();
    let ub = world.hosts[1].net.bind_udp(case.udp_port_b).unwrap();
    udp_send_in_place(
        &mut world.hosts[0].net,
        &ua,
        (case.udp_dst, case.udp_port_b),
        case.udp_msg,
    )
    .unwrap();
    world.tick(1);
    let due_ms = world.now_ms + 50; // 20 ms near + 30 ms far

    while world.now_ms + 1 < due_ms {
        let step = (due_ms - 1 - world.now_ms).min(5);
        world.tick(step);
        assert_eq!(
            udp_recv_in_place(&mut world.hosts[1].net, &ub).err(),
            Some(Error::WouldBlock),
            "UDP arrived early at {} ms (due {due_ms} ms)",
            world.now_ms
        );
    }
    assert_eq!(world.now_ms, due_ms - 1);
    world.tick(1);
    assert_eq!(world.now_ms, due_ms);
    let (msg, _) = udp_recv_in_place(&mut world.hosts[1].net, &ub).unwrap();
    assert_eq!(msg, case.udp_msg);
    world.hosts[0].net.close(ua).unwrap();
    world.hosts[1].net.close(ub).unwrap();

    let mut listener = world.hosts[1].net.listen(case.tcp_port).unwrap();
    let client = world.hosts[0]
        .net
        .connect(Endpoint::new(case.tcp_dst, case.tcp_port), LocalPort::Any)
        .unwrap();
    let (server, rtt_elapsed) =
        world.accept_established((0, 1), &client, &mut listener, 120, 5, case.tcp_label);
    assert!(
        rtt_elapsed >= 100,
        "{}: handshake finished faster than 100 ms RTT: {rtt_elapsed} ms",
        case.tcp_label
    );
    drive_tcp_echo(world, 0, 1, &client, &server, case.tcp_msg);
    world.hosts[0].net.close(client).unwrap();
    world.hosts[1].net.close(server).unwrap();
    world.hosts[1].net.close(listener).unwrap();
}

#[test]
fn router_link_delay_ipv4_and_ipv6_tcp_and_udp() {
    let mut world = two_host_world(
        Link {
            delay: 20,
            holds: 32,
        },
        Link {
            delay: 30,
            holds: 32,
        },
    );
    let dst_v4 = Address::V4([10, 2, 0, 2]);
    let dst_v6 = Address::from(Ipv6Address::new(0xfd00, 2, 0, 0, 0, 0, 0, 2));

    run_delayed_udp_and_tcp(
        &mut world,
        &DelayCase {
            udp_dst: dst_v4,
            udp_port_a: 5200,
            udp_port_b: 5201,
            udp_msg: b"delayed-udp",
            tcp_dst: dst_v6,
            tcp_port: 8200,
            tcp_msg: b"delayed-v6-tcp-data",
            tcp_label: "delayed IPv6 TCP",
        },
    );
    run_delayed_udp_and_tcp(
        &mut world,
        &DelayCase {
            udp_dst: dst_v6,
            udp_port_a: 5202,
            udp_port_b: 5203,
            udp_msg: b"delayed-v6-udp",
            tcp_dst: dst_v4,
            tcp_port: 8204,
            tcp_msg: b"delayed-v4-tcp-data",
            tcp_label: "delayed IPv4 TCP",
        },
    );
}

fn exercise_full_link_udp(world: &mut World, dst_b: Address) {
    let ua = world.hosts[0].net.bind_udp(5300).unwrap();
    let ub = world.hosts[1].net.bind_udp(5301).unwrap();
    for i in 0u8..6 {
        udp_send_in_place(&mut world.hosts[0].net, &ua, (dst_b, 5301), &[b'U', i]).unwrap();
    }
    world.tick_only(0, 1);
    let drops_after_udp = world.wire.drops().full;
    assert!(
        drops_after_udp >= 4,
        "expected >=4 full-link UDP drops, got {drops_after_udp}"
    );

    for _ in 0..20 {
        world.tick(2);
    }
    let mut got_udp = 0usize;
    loop {
        match udp_recv_in_place(&mut world.hosts[1].net, &ub) {
            Ok(_) => got_udp += 1,
            Err(Error::WouldBlock) => break,
            Err(e) => panic!("unexpected UDP recv error after full-link burst: {e:?}"),
        }
    }
    assert_eq!(got_udp, 2, "exactly 2 datagrams fit in holds=2 link");
    udp_send_in_place(&mut world.hosts[0].net, &ua, (dst_b, 5301), b"after-drop").unwrap();
    for _ in 0..20 {
        world.tick(2);
    }
    let (after, _) = udp_recv_in_place(&mut world.hosts[1].net, &ub).unwrap();
    assert_eq!(after, b"after-drop");
    world.hosts[0].net.close(ua).unwrap();
    world.hosts[1].net.close(ub).unwrap();
}

fn exercise_full_link_tcp(world: &mut World, dst_b: Address) {
    const MAX_ITERS: usize = 2000;
    let mut listener = world.hosts[1].net.listen(8300).unwrap();
    let client = world.hosts[0]
        .net
        .connect(Endpoint::new(dst_b, 8300), LocalPort::Any)
        .unwrap();
    let (server, _) =
        world.accept_established((0, 1), &client, &mut listener, 60, 5, "TCP on small queue");
    let drops_before_tcp = world.wire.drops().full;
    let payload: Vec<u8> = (0..10_000usize)
        .map(|i| ((i * 13 + 3) % 251) as u8)
        .collect();
    let mut sent = 0usize;
    let mut received = Vec::new();
    let mut completed = false;
    for step in 0..MAX_ITERS {
        if sent < payload.len() {
            sent += tcp_send_in_place(&mut world.hosts[0].net, &client, &payload[sent..]).unwrap();
        }
        if step % 3 == 0 || sent == payload.len() {
            world.tick(10);
        } else {
            world.tick_only(0, 1);
        }
        tcp_recv_in_place(&mut world.hosts[1].net, &server, &mut received)
            .expect("server TCP recv failed during full-link transfer");
        if received.len() == payload.len() {
            completed = true;
            break;
        }
    }
    assert!(
        completed,
        "full-link TCP transfer did not finish in {MAX_ITERS} iterations: \
         sent {sent}/{}, received {}/{} bytes",
        payload.len(),
        received.len(),
        payload.len(),
    );
    assert!(
        world.wire.drops().full > drops_before_tcp,
        "TCP transfer should experience at least one full-link drop to test recovery"
    );
    assert_eq!(
        received,
        payload,
        "TCP must recover all {} bytes intact after full-link drops (received {})",
        payload.len(),
        received.len(),
    );
    world.hosts[0].net.close(client).unwrap();
    world.hosts[1].net.close(server).unwrap();
    world.hosts[1].net.close(listener).unwrap();
}

#[test]
fn router_full_link_backpressure_and_recovery() {
    let mut world = two_host_world(
        Link {
            delay: 5,
            holds: 16,
        },
        Link { delay: 5, holds: 2 },
    );
    let dst_b = Address::V4([10, 2, 0, 2]);
    exercise_full_link_udp(&mut world, dst_b);
    exercise_full_link_tcp(&mut world, dst_b);
}

fn exercise_unrouted_tcp_timeout(world: &mut World, blackhole_v4: Address, blackhole_v6: Address) {
    let c4 = world.hosts[0]
        .net
        .connect_with(
            Endpoint::new(blackhole_v4, 80),
            LocalPort::Any,
            TcpOptions::new().timeout(Some(Duration::from_millis(400))),
        )
        .unwrap();
    let c6 = world.hosts[0]
        .net
        .connect_with(
            Endpoint::new(blackhole_v6, 80),
            LocalPort::Any,
            TcpOptions::new().timeout(Some(Duration::from_millis(400))),
        )
        .unwrap();
    for _ in 0..80 {
        world.tick(10);
    }
    assert!(
        world.wire.drops().unrouted >= 4,
        "router must drop unrouted TCP SYNs"
    );
    assert_eq!(
        world.hosts[0].net.tcp(&c4).status().unwrap().state,
        State::Closed
    );
    assert_eq!(
        world.hosts[0].net.tcp(&c6).status().unwrap().state,
        State::Closed
    );
    let mut sink = Vec::new();
    assert_eq!(
        tcp_recv_in_place(&mut world.hosts[0].net, &c4, &mut sink),
        Err(RecvError::TimedOut)
    );
    assert_eq!(
        tcp_recv_in_place(&mut world.hosts[0].net, &c6, &mut sink),
        Err(RecvError::TimedOut)
    );
    world.hosts[0].net.close(c4).unwrap();
    world.hosts[0].net.close(c6).unwrap();
}

fn assert_host_without_routes_refuses_off_subnet(
    world: &mut World,
    ub: &UdpSocket,
    blackhole_v4: Address,
    blackhole_v6: Address,
) {
    world.hosts[1].net.set_routes(&[]).unwrap();
    world.tick(1);
    let taken_before = world.wire.taken();
    udp_send_in_place(
        &mut world.hosts[1].net,
        ub,
        (blackhole_v4, 9999),
        b"no-host-route-v4",
    )
    .unwrap();
    udp_send_in_place(
        &mut world.hosts[1].net,
        ub,
        (blackhole_v6, 9999),
        b"no-host-route-v6",
    )
    .unwrap();
    for _ in 0..10 {
        world.tick(2);
    }
    assert_eq!(
        world.wire.taken(),
        taken_before,
        "host with no route must not emit packets onto the router"
    );
    let b_err = world.hosts[1].net.udp_mut(ub).take_error().unwrap();
    assert!(
        b_err.is_some(),
        "host with no route must record UDP send refusal"
    );
}

#[test]
fn router_unrouted_address_ipv4_and_ipv6() {
    let mut world = two_host_world(
        Link {
            delay: 1,
            holds: 16,
        },
        Link {
            delay: 1,
            holds: 16,
        },
    );
    let blackhole_v4 = Address::V4([198, 51, 100, 99]);
    let blackhole_v6 = Address::from(Ipv6Address::new(0x2001, 0x0db8, 0xdead, 0, 0, 0, 0, 0x99));

    let ua = world.hosts[0].net.bind_udp(5400).unwrap();
    udp_send_in_place(
        &mut world.hosts[0].net,
        &ua,
        (blackhole_v4, 9999),
        b"lost-v4",
    )
    .unwrap();
    udp_send_in_place(
        &mut world.hosts[0].net,
        &ua,
        (blackhole_v6, 9999),
        b"lost-v6",
    )
    .unwrap();
    for _ in 0..10 {
        world.tick(2);
    }
    assert_eq!(
        world.wire.drops().unrouted,
        2,
        "router must count both unrouted UDP packets"
    );

    exercise_unrouted_tcp_timeout(&mut world, blackhole_v4, blackhole_v6);

    let ub = world.hosts[1].net.bind_udp(5401).unwrap();
    udp_send_in_place(
        &mut world.hosts[0].net,
        &ua,
        (Address::V4([10, 2, 0, 2]), 5401),
        b"still-ok",
    )
    .unwrap();
    for _ in 0..10 {
        world.tick(2);
    }
    let (ok_msg, _) = udp_recv_in_place(&mut world.hosts[1].net, &ub).unwrap();
    assert_eq!(ok_msg, b"still-ok");

    assert_host_without_routes_refuses_off_subnet(&mut world, &ub, blackhole_v4, blackhole_v6);

    world.hosts[0].net.close(ua).unwrap();
    world.hosts[1].net.close(ub).unwrap();
}

fn any_ip_world() -> World {
    let mut wcfg = wire_config(2, 3, 3);
    let link = Link {
        delay: 1,
        holds: 32,
    };
    let pa = wcfg.attach(link).unwrap();
    let pb = wcfg.attach(link).unwrap();
    assert!(wcfg.route(pfx(core_v4(10, 1, 0, 0), 24), pa));
    assert!(wcfg.route(pfx(core_v4(10, 2, 0, 0), 24), pb));
    assert!(wcfg.route(pfx(core_v4(198, 51, 100, 0), 24), pb));
    assert!(wcfg.route(pfx(core_v6([0xfd00, 1, 0, 0, 0, 0, 0, 0]), 64), pa));
    assert!(wcfg.route(pfx(core_v6([0xfd00, 2, 0, 0, 0, 0, 0, 0]), 64), pb));
    assert!(wcfg.route(
        pfx(core_v6([0x2001, 0x0db8, 0xcafe, 0, 0, 0, 0, 0]), 48),
        pb
    ));

    let ha = make_dual_host(pa, 1, 11, &[]);
    let mut hb = make_dual_host(
        pb,
        2,
        22,
        &[
            Route {
                cidr: Cidr::new(Address::V4([198, 51, 100, 0]), 24).unwrap(),
                via_router: Address::V4([10, 2, 0, 2]),
                preferred_until: None,
                expires_at: None,
            },
            Route {
                cidr: Cidr::new(
                    Address::from(Ipv6Address::new(0x2001, 0x0db8, 0xcafe, 0, 0, 0, 0, 0)),
                    48,
                )
                .unwrap(),
                via_router: Address::from(Ipv6Address::new(0xfd00, 2, 0, 0, 0, 0, 0, 2)),
                preferred_until: None,
                expires_at: None,
            },
        ],
    );
    hb.net.set_any_ip(true);
    assert!(hb.net.any_ip());

    let mut world = World::new(wcfg, vec![ha, hb]);
    world.tick(1);
    world
}

#[test]
fn any_ip_on_one_host_behind_router_ipv4_and_ipv6() {
    let site_v4 = Address::V4([198, 51, 100, 5]);
    let site_v6 = Address::from(Ipv6Address::new(0x2001, 0x0db8, 0xcafe, 0, 0, 0, 0, 5));
    let mut world = any_ip_world();

    let mut l4 = world.hosts[1].net.listen(80).unwrap();
    let mut l6 = world.hosts[1].net.listen(81).unwrap();
    let c4 = world.hosts[0]
        .net
        .connect(Endpoint::new(site_v4, 80), LocalPort::Any)
        .unwrap();
    let c6 = world.hosts[0]
        .net
        .connect(Endpoint::new(site_v6, 81), LocalPort::Any)
        .unwrap();

    let (s4, _) = world.accept_established((0, 1), &c4, &mut l4, 60, 2, "any_ip IPv4 TCP");
    let (s6, _) = world.accept_established((0, 1), &c6, &mut l6, 60, 2, "any_ip IPv6 TCP");
    assert_eq!(
        world.hosts[1].net.tcp(&s4).status().unwrap().local,
        Some(Endpoint::new(site_v4, 80))
    );
    assert_eq!(
        world.hosts[1].net.tcp(&s6).status().unwrap().local,
        Some(Endpoint::new(site_v6, 81))
    );
    drive_tcp_echo(&mut world, 0, 1, &c4, &s4, b"any-ip-v4-tcp");
    drive_tcp_echo(&mut world, 0, 1, &c6, &s6, b"any-ip-v6-tcp");
    world.hosts[0].net.close(c4).unwrap();
    world.hosts[0].net.close(c6).unwrap();
    world.hosts[1].net.close(s4).unwrap();
    world.hosts[1].net.close(s6).unwrap();
    world.hosts[1].net.close(l4).unwrap();
    world.hosts[1].net.close(l6).unwrap();

    let ua = world.hosts[0].net.bind_udp(5500).unwrap();
    let ub = world.hosts[1].net.bind_udp(5553).unwrap();
    udp_send_in_place(&mut world.hosts[0].net, &ua, (site_v4, 5553), b"q-v4").unwrap();
    udp_send_in_place(&mut world.hosts[0].net, &ua, (site_v6, 5553), b"q-v6").unwrap();
    for _ in 0..15 {
        world.tick(2);
    }
    for (expected_q, expected_site, reply_bytes) in [
        (&b"q-v4"[..], site_v4, &b"a-v4"[..]),
        (&b"q-v6"[..], site_v6, &b"a-v6"[..]),
    ] {
        let (q, meta) = udp_recv_in_place(&mut world.hosts[1].net, &ub).unwrap();
        assert_eq!(q, expected_q);
        assert_eq!(meta.local_address(), Some(expected_site));
        let reply_meta = UdpMetadata::new(meta.endpoint(), Some(expected_site));
        udp_send_in_place(&mut world.hosts[1].net, &ub, reply_meta, reply_bytes).unwrap();
    }
    for _ in 0..15 {
        world.tick(2);
    }
    let (r1, m1) = udp_recv_in_place(&mut world.hosts[0].net, &ua).unwrap();
    let (r2, m2) = udp_recv_in_place(&mut world.hosts[0].net, &ua).unwrap();
    assert_eq!(
        (r1.as_slice(), m1.endpoint()),
        (&b"a-v4"[..], Endpoint::new(site_v4, 5553))
    );
    assert_eq!(
        (r2.as_slice(), m2.endpoint()),
        (&b"a-v6"[..], Endpoint::new(site_v6, 5553))
    );
    world.hosts[0].net.close(ua).unwrap();
    world.hosts[1].net.close(ub).unwrap();
}
