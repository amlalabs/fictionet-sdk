//! Broader single-connection workloads compiled verbatim against upstream
//! `smoltcp 0.14.0` and `fictionet_net` (`program!` dual-expansion), leaving
//! `net/benches/against.rs` untouched as the fixed regression yardstick.
//!
//! Every workload:
//! - Uses identical MTU (1500 IP / 1514 Ethernet), checksums ON, and default
//!   TCP Timestamps ON on Fictionet.
//! - Verifies exact payload bytes delivered on both stacks.
//! - Checks zero heap allocations in steady state via `Bench::steady_state()`.

use divan::Bencher;
use fictionet_bench_support::Bench;

fn main() {
    if let Ok(spec) = std::env::var("FICTIONET_LOOP") {
        run_loop(&spec);
        return;
    }
    fictionet_bench_support::main();
}

/// `FICTIONET_LOOP="<row> <stack> <calls>"`: builds the row's world and makes
/// that many calls, nothing else, for counters taken around the whole
/// process (`perf stat`), the same way for every stack: the difference
/// between two call counts, divided by the difference, is one call. Rows:
/// `bulk` (`eth_bulk_1460`), `stream` (`tcp_stream_64k`), `rpc`
/// (`tcp_rpc_pingpong`), `lifecycle` (`tcp_lifecycle`).
fn run_loop(spec: &str) {
    let parts: Vec<&str> = spec.split_whitespace().collect();
    let [row, stack, calls] = parts[..] else {
        panic!("FICTIONET_LOOP is \"<row> <stack> <calls>\"");
    };
    let calls: usize = calls.parse().expect("calls is a number");
    macro_rules! rows {
        ($m:ident, $net:ident) => {{
            use $net::phy::Medium;
            match row {
                "bulk" => {
                    let mut w = $m::World::new(Medium::Ethernet, true);
                    (0..calls).for_each(|_| w.stream(1460));
                }
                "stream" => {
                    let mut w = $m::World::new(Medium::Ip, true);
                    (0..calls).for_each(|_| w.stream(64 * 1024));
                }
                "rpc" => {
                    let mut w = $m::World::new(Medium::Ip, true);
                    (0..calls).for_each(|_| w.rpc_pingpong(128));
                }
                "lifecycle" => {
                    let mut w = $m::World::new(Medium::Ip, false);
                    (0..calls).for_each(|_| w.lifecycle(256));
                }
                _ => panic!("no row {row}"),
            }
        }};
    }
    match stack {
        "smoltcp" => rows!(smol, smoltcp),
        "fictionet" => rows!(ours, fictionet_net),
        _ => panic!("no stack {stack}"),
    }
}

macro_rules! program {
    ($name:ident, $net:ident) => {
        mod $name {
            use std::cell::RefCell;
            use std::collections::VecDeque;
            use std::rc::Rc;

            use $net::iface::{Config, Interface, SocketHandle, SocketSet};
            use $net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
            use $net::socket::{tcp, udp};
            use $net::time::Instant;
            use $net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr};

            struct Link {
                queue: VecDeque<Vec<u8>>,
                spare: Vec<Vec<u8>>,
            }

            type Shared = Rc<RefCell<Link>>;

            pub struct Pipe {
                rx: Shared,
                tx: Shared,
                medium: Medium,
            }

            pub struct Rx(Vec<u8>, Shared);
            pub struct Tx(Shared);

            impl RxToken for Rx {
                fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
                    let r = f(&self.0);
                    self.1.borrow_mut().spare.push(self.0);
                    r
                }
            }

            impl TxToken for Tx {
                fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
                    let mut link = self.0.borrow_mut();
                    let mut packet = link.spare.pop().unwrap_or_default();
                    packet.clear();
                    packet.resize(len, 0);
                    let r = f(&mut packet);
                    link.queue.push_back(packet);
                    r
                }
            }

            impl Device for Pipe {
                type RxToken<'a> = Rx;
                type TxToken<'a> = Tx;

                fn receive(&mut self, _: Instant) -> Option<(Rx, Tx)> {
                    let packet = self.rx.borrow_mut().queue.pop_front()?;
                    Some((Rx(packet, self.rx.clone()), Tx(self.tx.clone())))
                }

                fn transmit(&mut self, _: Instant) -> Option<Tx> {
                    Some(Tx(self.tx.clone()))
                }

                fn capabilities(&self) -> DeviceCapabilities {
                    let mut caps = DeviceCapabilities::default();
                    caps.medium = self.medium;
                    caps.max_transmission_unit = match self.medium {
                        Medium::Ethernet => 1514,
                        _ => 1500,
                    };
                    caps
                }
            }

            fn link() -> Shared {
                let mut spare = Vec::with_capacity(128);
                for _ in 0..128 {
                    spare.push(Vec::with_capacity(1600));
                }
                Rc::new(RefCell::new(Link {
                    queue: VecDeque::with_capacity(128),
                    spare,
                }))
            }

            fn pipes(medium: Medium) -> (Pipe, Pipe) {
                let (x, y) = (link(), link());
                let a = Pipe {
                    rx: x.clone(),
                    tx: y.clone(),
                    medium,
                };
                (
                    a,
                    Pipe {
                        rx: y,
                        tx: x,
                        medium,
                    },
                )
            }

            fn iface(device: &mut Pipe, last: u8) -> Interface {
                let hardware = match device.medium {
                    Medium::Ethernet => {
                        HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last]))
                    }
                    _ => HardwareAddress::Ip,
                };
                let config = Config::new(hardware);
                let mut iface = Interface::new(config, device, Instant::from_millis(0));
                iface.update_ip_addrs(|addrs| {
                    addrs
                        .push(IpCidr::new(IpAddress::v4(10, 0, 0, last), 24))
                        .unwrap();
                });
                iface
            }

            fn pattern(len: usize, seed: u8) -> Vec<u8> {
                let mut out = vec![0u8; len];
                let mut i = 0;
                while i < len {
                    out[i] = seed.wrapping_add((i.wrapping_mul(31) ^ (i >> 3)) as u8);
                    i += 1;
                }
                out
            }

            pub struct World {
                a: Interface,
                b: Interface,
                da: Pipe,
                db: Pipe,
                sa: SocketSet<'static>,
                sb: SocketSet<'static>,
                client: SocketHandle,
                server: SocketHandle,
                ua: SocketHandle,
                ub: SocketHandle,
                now: i64,
                port: u16,
                tx_buf: Vec<u8>,
                reply_buf: Vec<u8>,
                rx_buf: Vec<u8>,
            }

            impl World {
                pub fn new(medium: Medium, connect: bool) -> Self {
                    let (mut da, mut db) = pipes(medium);
                    let a = iface(&mut da, 1);
                    let b = iface(&mut db, 2);
                    let mut sa = SocketSet::new(Vec::with_capacity(2));
                    let mut sb = SocketSet::new(Vec::with_capacity(2));

                    let mut srv = tcp::Socket::new(
                        tcp::SocketBuffer::new(vec![0; 65535]),
                        tcp::SocketBuffer::new(vec![0; 65535]),
                    );
                    srv.set_ack_delay(None);
                    if connect {
                        srv.listen(80).unwrap();
                    }
                    let server = sb.add(srv);

                    let mut cli = tcp::Socket::new(
                        tcp::SocketBuffer::new(vec![0; 65535]),
                        tcp::SocketBuffer::new(vec![0; 65535]),
                    );
                    cli.set_ack_delay(None);
                    let client = sa.add(cli);

                    let meta = || vec![udp::PacketMetadata::EMPTY; 16];
                    let mut client_udp = udp::Socket::new(
                        udp::PacketBuffer::new(meta(), vec![0; 16384]),
                        udp::PacketBuffer::new(meta(), vec![0; 16384]),
                    );
                    client_udp.bind(5000).unwrap();
                    let ua = sa.add(client_udp);

                    let mut server_udp = udp::Socket::new(
                        udp::PacketBuffer::new(meta(), vec![0; 16384]),
                        udp::PacketBuffer::new(meta(), vec![0; 16384]),
                    );
                    server_udp.bind(5001).unwrap();
                    let ub = sb.add(server_udp);

                    let mut world = Self {
                        a,
                        b,
                        da,
                        db,
                        sa,
                        sb,
                        client,
                        server,
                        ua,
                        ub,
                        now: 0,
                        port: 10000,
                        tx_buf: pattern(65536, 0x5a),
                        reply_buf: pattern(256, 0xa5),
                        rx_buf: vec![0; 65536],
                    };
                    if connect {
                        world
                            .sa
                            .get_mut::<tcp::Socket<'_>>(world.client)
                            .connect(world.a.context(), (IpAddress::v4(10, 0, 0, 2), 80), 10000)
                            .unwrap();
                        for _ in 0..4 {
                            world.poll_until_quiet();
                        }
                        assert!(
                            world.sa.get::<tcp::Socket<'_>>(world.client).may_send(),
                            "connected"
                        );
                    }
                    world
                }

                fn poll_until_quiet(&mut self) {
                    let now = Instant::from_millis(self.now);
                    loop {
                        self.a.poll(now, &mut self.da, &mut self.sa);
                        self.b.poll(now, &mut self.db, &mut self.sb);
                        if self.da.rx.borrow().queue.is_empty()
                            && self.db.rx.borrow().queue.is_empty()
                        {
                            return;
                        }
                    }
                }

                /// Sustained streaming of `total` bytes from client to server,
                /// verifying exact byte equality.
                pub fn stream(&mut self, total: usize) {
                    self.now += 1;
                    let mut sent = 0;
                    let mut recv = 0;
                    let now = Instant::from_millis(self.now);
                    while recv < total {
                        if sent < total {
                            let c = self.sa.get_mut::<tcp::Socket<'_>>(self.client);
                            if c.can_send() {
                                sent += c.send_slice(&self.tx_buf[sent..total]).unwrap();
                            }
                        }
                        self.a.poll(now, &mut self.da, &mut self.sa);
                        self.b.poll(now, &mut self.db, &mut self.sb);
                        let s = self.sb.get_mut::<tcp::Socket<'_>>(self.server);
                        while s.can_recv() {
                            recv += s.recv_slice(&mut self.rx_buf[recv..total]).unwrap();
                        }
                    }
                    self.poll_until_quiet();
                    assert_eq!(&self.rx_buf[..total], &self.tx_buf[..total]);
                }

                /// Bidirectional RPC ping-pong: client sends `len` bytes, server
                /// reads and verifies, server replies `len` bytes, client reads
                /// and verifies.
                pub fn rpc_pingpong(&mut self, len: usize) {
                    self.now += 1;
                    let now = Instant::from_millis(self.now);
                    assert_eq!(
                        self.sa
                            .get_mut::<tcp::Socket<'_>>(self.client)
                            .send_slice(&self.tx_buf[..len])
                            .unwrap(),
                        len
                    );
                    let mut request_got = 0;
                    while request_got < len {
                        self.a.poll(now, &mut self.da, &mut self.sa);
                        self.b.poll(now, &mut self.db, &mut self.sb);
                        let s = self.sb.get_mut::<tcp::Socket<'_>>(self.server);
                        while s.can_recv() {
                            request_got +=
                                s.recv_slice(&mut self.rx_buf[request_got..len]).unwrap();
                        }
                    }
                    assert_eq!(&self.rx_buf[..len], &self.tx_buf[..len]);
                    assert_eq!(
                        self.sb
                            .get_mut::<tcp::Socket<'_>>(self.server)
                            .send_slice(&self.reply_buf[..len])
                            .unwrap(),
                        len
                    );
                    let mut reply_got = 0;
                    while reply_got < len {
                        self.b.poll(now, &mut self.db, &mut self.sb);
                        self.a.poll(now, &mut self.da, &mut self.sa);
                        let c = self.sa.get_mut::<tcp::Socket<'_>>(self.client);
                        while c.can_recv() {
                            reply_got += c.recv_slice(&mut self.rx_buf[reply_got..len]).unwrap();
                        }
                    }
                    self.poll_until_quiet();
                    assert_eq!(&self.rx_buf[..len], &self.reply_buf[..len]);
                }

                /// Full TCP connection lifecycle: 3-way handshake, 256-byte
                /// transfer, graceful FIN/ACK close on both ends, then reset
                /// out of TIME-WAIT for the next iteration (zero steady-state
                /// allocations).
                pub fn lifecycle(&mut self, len: usize) {
                    self.now += 1;
                    let port = self.port;
                    self.port = if self.port == 60000 {
                        10000
                    } else {
                        self.port + 1
                    };
                    self.sb.get_mut::<tcp::Socket<'_>>(self.server).abort();
                    self.sa.get_mut::<tcp::Socket<'_>>(self.client).abort();
                    self.poll_until_quiet();

                    self.sb
                        .get_mut::<tcp::Socket<'_>>(self.server)
                        .listen(80)
                        .unwrap();
                    self.sa
                        .get_mut::<tcp::Socket<'_>>(self.client)
                        .connect(self.a.context(), (IpAddress::v4(10, 0, 0, 2), 80), port)
                        .unwrap();

                    let now = Instant::from_millis(self.now);
                    while !self.sa.get::<tcp::Socket<'_>>(self.client).may_send()
                        || !self.sb.get::<tcp::Socket<'_>>(self.server).may_recv()
                    {
                        self.a.poll(now, &mut self.da, &mut self.sa);
                        self.b.poll(now, &mut self.db, &mut self.sb);
                    }
                    assert_eq!(
                        self.sa
                            .get_mut::<tcp::Socket<'_>>(self.client)
                            .send_slice(&self.tx_buf[..len])
                            .unwrap(),
                        len
                    );
                    let mut got = 0;
                    while got < len {
                        self.a.poll(now, &mut self.da, &mut self.sa);
                        self.b.poll(now, &mut self.db, &mut self.sb);
                        let s = self.sb.get_mut::<tcp::Socket<'_>>(self.server);
                        while s.can_recv() {
                            got += s.recv_slice(&mut self.rx_buf[got..len]).unwrap();
                        }
                    }
                    assert_eq!(&self.rx_buf[..len], &self.tx_buf[..len]);

                    self.sa.get_mut::<tcp::Socket<'_>>(self.client).close();
                    self.poll_until_quiet();
                    self.sb.get_mut::<tcp::Socket<'_>>(self.server).close();
                    self.poll_until_quiet();
                    assert_eq!(
                        self.sb.get::<tcp::Socket<'_>>(self.server).state(),
                        tcp::State::Closed
                    );
                    assert_eq!(
                        self.sa.get::<tcp::Socket<'_>>(self.client).state(),
                        tcp::State::TimeWait
                    );
                }

                /// Single UDP datagram of `len` bytes, verified byte-for-byte.
                pub fn udp_one(&mut self, len: usize) {
                    self.now += 1;
                    let to = (IpAddress::v4(10, 0, 0, 2), 5001);
                    self.sa
                        .get_mut::<udp::Socket<'_>>(self.ua)
                        .send_slice(&self.tx_buf[..len], to)
                        .unwrap();
                    self.poll_until_quiet();
                    let (n, _) = self
                        .sb
                        .get_mut::<udp::Socket<'_>>(self.ub)
                        .recv_slice(&mut self.rx_buf[..len])
                        .unwrap();
                    assert_eq!(n, len);
                    assert_eq!(&self.rx_buf[..len], &self.tx_buf[..len]);
                }

                /// Burst of `count` UDP datagrams of `len` bytes each, queued
                /// together, polled once, and verified in order.
                pub fn udp_burst(&mut self, count: usize, len: usize) {
                    self.now += 1;
                    let to = (IpAddress::v4(10, 0, 0, 2), 5001);
                    {
                        let ua = self.sa.get_mut::<udp::Socket<'_>>(self.ua);
                        for i in 0..count {
                            let off = i * len;
                            ua.send_slice(&self.tx_buf[off..off + len], to).unwrap();
                        }
                    }
                    self.poll_until_quiet();
                    let ub = self.sb.get_mut::<udp::Socket<'_>>(self.ub);
                    for i in 0..count {
                        let off = i * len;
                        let (n, _) = ub.recv_slice(&mut self.rx_buf[..len]).unwrap();
                        assert_eq!(n, len);
                        assert_eq!(&self.rx_buf[..len], &self.tx_buf[off..off + len]);
                    }
                }

                /// Sustained stream with deterministic adjacent-packet reordering.
                pub fn stream_reordered(&mut self, total: usize) {
                    self.now += 1;
                    let now = Instant::from_millis(self.now);
                    let mut sent = 0;
                    let mut recv = 0;
                    while recv < total {
                        if sent < total {
                            let c = self.sa.get_mut::<tcp::Socket<'_>>(self.client);
                            if c.can_send() {
                                sent += c.send_slice(&self.tx_buf[sent..total]).unwrap();
                            }
                        }
                        self.a.poll(now, &mut self.da, &mut self.sa);
                        {
                            let mut link = self.db.rx.borrow_mut();
                            let pairs = link.queue.len() / 2;
                            for p in 0..pairs {
                                link.queue.swap(2 * p, 2 * p + 1);
                            }
                        }
                        self.b.poll(now, &mut self.db, &mut self.sb);
                        let s = self.sb.get_mut::<tcp::Socket<'_>>(self.server);
                        while s.can_recv() {
                            recv += s.recv_slice(&mut self.rx_buf[recv..total]).unwrap();
                        }
                    }
                    self.poll_until_quiet();
                    assert_eq!(&self.rx_buf[..total], &self.tx_buf[..total]);
                }

                /// Sustained stream with deterministic mid-burst packet drop & recovery.
                pub fn stream_loss_recovery(&mut self, total: usize) {
                    self.now += 1;
                    let mut sent = 0;
                    let mut recv = 0;
                    let mut dropped = false;
                    while recv < total {
                        let now = Instant::from_millis(self.now);
                        if sent < total {
                            let c = self.sa.get_mut::<tcp::Socket<'_>>(self.client);
                            if c.can_send() {
                                sent += c.send_slice(&self.tx_buf[sent..total]).unwrap();
                            }
                        }
                        self.a.poll(now, &mut self.da, &mut self.sa);
                        if !dropped {
                            let mut link = self.db.rx.borrow_mut();
                            if link.queue.len() >= 2
                                && let Some(pkt) = link.queue.pop_front()
                            {
                                link.spare.push(pkt);
                                dropped = true;
                            }
                        }
                        self.b.poll(now, &mut self.db, &mut self.sb);
                        let s = self.sb.get_mut::<tcp::Socket<'_>>(self.server);
                        while s.can_recv() {
                            recv += s.recv_slice(&mut self.rx_buf[recv..total]).unwrap();
                        }
                        if recv < total
                            && self.da.rx.borrow().queue.is_empty()
                            && self.db.rx.borrow().queue.is_empty()
                        {
                            self.now += 50;
                        }
                    }
                    assert!(dropped, "expected deterministic mid-burst drop");
                    self.poll_until_quiet();
                    assert_eq!(&self.rx_buf[..total], &self.tx_buf[..total]);
                }
            }
        }
    };
}

program!(smol, smoltcp);
program!(ours, fictionet_net);

const STACKS: [&str; 2] = ["smoltcp", "fictionet"];

fn run_stream(bencher: Bencher<'_, '_>, stack: &str, name: &str, bytes: usize, eth: bool) {
    let bench = Bench::new(bencher)
        .case(format!("{name} {stack}"))
        .items(1)
        .steady_state();
    if stack == "smoltcp" {
        let medium = if eth {
            smoltcp::phy::Medium::Ethernet
        } else {
            smoltcp::phy::Medium::Ip
        };
        let mut world = smol::World::new(medium, true);
        bench.run(|| world.stream(bytes));
    } else {
        let medium = if eth {
            fictionet_net::phy::Medium::Ethernet
        } else {
            fictionet_net::phy::Medium::Ip
        };
        let mut world = ours::World::new(medium, true);
        bench.run(|| world.stream(bytes));
    }
}

#[divan::bench(args = STACKS)]
fn tcp_stream_16k(bencher: Bencher<'_, '_>, stack: &str) {
    run_stream(bencher, stack, "tcp_stream_16k", 16 * 1024, false);
}

#[divan::bench(args = STACKS)]
fn tcp_stream_64k(bencher: Bencher<'_, '_>, stack: &str) {
    run_stream(bencher, stack, "tcp_stream_64k", 64 * 1024, false);
}

#[divan::bench(args = STACKS)]
fn eth_bulk_1460(bencher: Bencher<'_, '_>, stack: &str) {
    run_stream(bencher, stack, "eth_bulk_1460", 1460, true);
}

#[divan::bench(args = STACKS)]
fn eth_stream_16k(bencher: Bencher<'_, '_>, stack: &str) {
    run_stream(bencher, stack, "eth_stream_16k", 16 * 1024, true);
}

#[divan::bench(args = STACKS)]
fn tcp_rpc_pingpong(bencher: Bencher<'_, '_>, stack: &str) {
    let bench = Bench::new(bencher)
        .case(format!("tcp_rpc_pingpong {stack}"))
        .items(1)
        .steady_state();
    if stack == "smoltcp" {
        let mut world = smol::World::new(smoltcp::phy::Medium::Ip, true);
        bench.run(|| world.rpc_pingpong(128));
    } else {
        let mut world = ours::World::new(fictionet_net::phy::Medium::Ip, true);
        bench.run(|| world.rpc_pingpong(128));
    }
}

#[divan::bench(args = STACKS)]
fn tcp_lifecycle(bencher: Bencher<'_, '_>, stack: &str) {
    let bench = Bench::new(bencher)
        .case(format!("tcp_lifecycle {stack}"))
        .items(1)
        .steady_state();
    if stack == "smoltcp" {
        let mut world = smol::World::new(smoltcp::phy::Medium::Ip, false);
        bench.run(|| world.lifecycle(256));
    } else {
        let mut world = ours::World::new(fictionet_net::phy::Medium::Ip, false);
        bench.run(|| world.lifecycle(256));
    }
}

fn run_udp(bencher: Bencher<'_, '_>, stack: &str, name: &str, len: usize, eth: bool) {
    let bench = Bench::new(bencher)
        .case(format!("{name} {stack}"))
        .items(1)
        .steady_state();
    if stack == "smoltcp" {
        let medium = if eth {
            smoltcp::phy::Medium::Ethernet
        } else {
            smoltcp::phy::Medium::Ip
        };
        let mut world = smol::World::new(medium, false);
        bench.run(|| world.udp_one(len));
    } else {
        let medium = if eth {
            fictionet_net::phy::Medium::Ethernet
        } else {
            fictionet_net::phy::Medium::Ip
        };
        let mut world = ours::World::new(medium, false);
        bench.run(|| world.udp_one(len));
    }
}

#[divan::bench(args = STACKS)]
fn udp_64(bencher: Bencher<'_, '_>, stack: &str) {
    run_udp(bencher, stack, "udp_64", 64, false);
}

#[divan::bench(args = STACKS)]
fn udp_1400(bencher: Bencher<'_, '_>, stack: &str) {
    run_udp(bencher, stack, "udp_1400", 1400, false);
}

#[divan::bench(args = STACKS)]
fn udp_eth_64(bencher: Bencher<'_, '_>, stack: &str) {
    run_udp(bencher, stack, "udp_eth_64", 64, true);
}

#[divan::bench(args = STACKS)]
fn udp_burst_8(bencher: Bencher<'_, '_>, stack: &str) {
    let bench = Bench::new(bencher)
        .case(format!("udp_burst_8 {stack}"))
        .items(1)
        .steady_state();
    if stack == "smoltcp" {
        let mut world = smol::World::new(smoltcp::phy::Medium::Ip, false);
        bench.run(|| world.udp_burst(8, 256));
    } else {
        let mut world = ours::World::new(fictionet_net::phy::Medium::Ip, false);
        bench.run(|| world.udp_burst(8, 256));
    }
}

#[divan::bench(args = STACKS)]
fn tcp_reorder_16k(bencher: Bencher<'_, '_>, stack: &str) {
    let bench = Bench::new(bencher)
        .case(format!("tcp_reorder_16k {stack}"))
        .items(1)
        .steady_state();
    if stack == "smoltcp" {
        let mut world = smol::World::new(smoltcp::phy::Medium::Ip, true);
        bench.run(|| world.stream_reordered(16 * 1024));
    } else {
        let mut world = ours::World::new(fictionet_net::phy::Medium::Ip, true);
        bench.run(|| world.stream_reordered(16 * 1024));
    }
}

#[divan::bench(args = STACKS)]
fn tcp_loss_recovery_16k(bencher: Bencher<'_, '_>, stack: &str) {
    let bench = Bench::new(bencher)
        .case(format!("tcp_loss_recovery_16k {stack}"))
        .items(1)
        .steady_state();
    if stack == "smoltcp" {
        let mut world = smol::World::new(smoltcp::phy::Medium::Ip, true);
        world.stream(16 * 1024);
        bench.run(|| world.stream_loss_recovery(16 * 1024));
    } else {
        let mut world = ours::World::new(fictionet_net::phy::Medium::Ip, true);
        world.stream(16 * 1024);
        bench.run(|| world.stream_loss_recovery(16 * 1024));
    }
}
