//! Broader single-connection workloads on upstream `smoltcp 0.14.0` and on
//! `fictionet_net`: `smol` and `ours`, the same steps written once for each
//! crate's socket calls, leaving `against` untouched as the fixed
//! regression yardstick.
//!
//! Every workload:
//! - Uses identical MTU (1500 IP / 1514 Ethernet), checksums ON, and default
//!   TCP Timestamps ON on Fictionet.
//! - Verifies exact payload bytes delivered on both stacks.
//! - Checks zero heap allocations in steady state via `Bench::steady_state()`.

use divan::Bencher;
use fictionet_bench_support::Bench;

mod pipe;
mod support;

/// The workloads run on a `Net` (`ours`, rows `fictionet`) and on the
/// interface and the socket set's own calls (`raw`, rows `fictionet-raw`).
fn main() {
    fictionet_bench_support::main();
}

mod smol {

    use super::support::Fixed;
    use smoltcp::iface::{Config, Interface, SocketHandle, SocketSet};
    use smoltcp::socket::{tcp, udp};
    use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr};

    super::pipe::pipe!(smoltcp, 128);

    fn iface(device: &mut Pipe, last: u8) -> Interface {
        let hardware = match device.medium {
            Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last])),
            Medium::Ip => HardwareAddress::Ip,
        };
        let config = Config::fixed(hardware);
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
                if self.da.rx.borrow().queue.is_empty() && self.db.rx.borrow().queue.is_empty() {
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
                    request_got += s.recv_slice(&mut self.rx_buf[request_got..len]).unwrap();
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

mod ours {

    use super::support::{net_config, net_limits};
    use fictionet_net::socket::tcp;
    use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint};
    use fictionet_net::{Limits, Net, OwnedNet, TcpStream, UdpMetadata, UdpSocket};

    super::pipe::pipe!(fictionet_net, 128);

    fn net(device: &mut Pipe, last: u8, limits: Limits) -> OwnedNet {
        let hardware = match device.medium {
            Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last])),
            Medium::Ip => HardwareAddress::Ip,
        };
        let config = net_config(hardware, u32::from(last));
        let mut net = Net::owned(config, limits, device, Instant::from_millis(0)).unwrap();
        net.iface_mut()
            .update_ip_addrs(|addrs| {
                addrs
                    .push(IpCidr::new(IpAddress::v4(10, 0, 0, last), 24).unwrap())
                    .unwrap();
            })
            .unwrap();
        net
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

    /// The server's address and TCP port.
    const fn server_end() -> IpEndpoint {
        IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 80)
    }

    /// The server's address and UDP port.
    const fn udp_end() -> IpEndpoint {
        IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 5001)
    }

    pub struct World {
        a: OwnedNet,
        b: OwnedNet,
        da: Pipe,
        db: Pipe,
        /// The connection, both ends: `None` until one is made.
        client: Option<TcpStream>,
        server: Option<TcpStream>,
        ua: UdpSocket,
        ub: UdpSocket,
        now: i64,
        port: u16,
        tx_buf: Vec<u8>,
        reply_buf: Vec<u8>,
        rx_buf: Vec<u8>,
    }

    impl World {
        pub fn new(medium: Medium, connect: bool) -> Self {
            let (mut da, mut db) = pipes(medium);
            let mut a = net(&mut da, 1, net_limits(1, 65535, 1, 16, 16384));
            let mut b = net(&mut db, 2, net_limits(1, 65535, 1, 16, 16384));
            let ua = a.udp_bind(5000).unwrap();
            let ub = b.udp_bind(5001).unwrap();
            let mut world = Self {
                a,
                b,
                da,
                db,
                client: None,
                server: None,
                ua,
                ub,
                now: 0,
                port: 10000,
                tx_buf: pattern(65536, 0x5a),
                reply_buf: pattern(256, 0xa5),
                rx_buf: vec![0; 65536],
            };
            if connect {
                let mut listener = world.b.tcp_listen_with(80, |o| o.ack_delay = None).unwrap();
                let client = world
                    .a
                    .tcp_connect_with(server_end(), 10000, |o| o.ack_delay = None)
                    .unwrap();
                for _ in 0..4 {
                    world.poll_until_quiet();
                }
                let server = world.b.accept(&mut listener).unwrap().expect("accepted");
                world.b.close(listener).unwrap();
                assert!(world.a.tcp(&client).status().unwrap().may_send, "connected");
                world.client = Some(client);
                world.server = Some(server);
            }
            world
        }

        /// The connection, taken out for a call and put back after it.
        const fn ends(&mut self) -> (TcpStream, TcpStream) {
            (
                self.client.take().expect("connected"),
                self.server.take().expect("connected"),
            )
        }

        fn poll_until_quiet(&mut self) {
            let now = Instant::from_millis(self.now);
            loop {
                self.a.poll(now, &mut self.da);
                self.b.poll(now, &mut self.db);
                if self.da.rx.borrow().queue.is_empty() && self.db.rx.borrow().queue.is_empty() {
                    return;
                }
            }
        }

        /// Reads what the server's socket holds into `rx_buf[*got..end]`,
        /// inline at each call as the loop it stands for.
        #[allow(clippy::inline_always, reason = "the loop it stands for is inline")]
        #[inline(always)]
        fn read_server(&mut self, server: &TcpStream, got: &mut usize, end: usize) {
            let mut tcp = self.b.tcp(server);
            while let Ok(n @ 1..) = tcp.recv_slice(&mut self.rx_buf[*got..end]) {
                *got += n;
            }
        }

        /// Sustained streaming of `total` bytes from client to server,
        /// verifying exact byte equality.
        pub fn stream(&mut self, total: usize) {
            let (client, server) = self.ends();
            self.now += 1;
            let mut sent = 0;
            let mut recv = 0;
            let now = Instant::from_millis(self.now);
            while recv < total {
                if sent < total {
                    sent += self
                        .a
                        .tcp(&client)
                        .send_slice(&self.tx_buf[sent..total])
                        .unwrap();
                }
                self.a.poll(now, &mut self.da);
                self.b.poll(now, &mut self.db);
                self.read_server(&server, &mut recv, total);
            }
            self.poll_until_quiet();
            assert_eq!(&self.rx_buf[..total], &self.tx_buf[..total]);
            self.client = Some(client);
            self.server = Some(server);
        }

        /// Bidirectional RPC ping-pong: client sends `len` bytes, server
        /// reads and verifies, server replies `len` bytes, client reads
        /// and verifies.
        pub fn rpc_pingpong(&mut self, len: usize) {
            let (client, server) = self.ends();
            self.now += 1;
            let now = Instant::from_millis(self.now);
            assert_eq!(
                self.a.tcp(&client).send_slice(&self.tx_buf[..len]).unwrap(),
                len
            );
            let mut request_got = 0;
            while request_got < len {
                self.a.poll(now, &mut self.da);
                self.b.poll(now, &mut self.db);
                self.read_server(&server, &mut request_got, len);
            }
            assert_eq!(&self.rx_buf[..len], &self.tx_buf[..len]);
            assert_eq!(
                self.b
                    .tcp(&server)
                    .send_slice(&self.reply_buf[..len])
                    .unwrap(),
                len
            );
            let mut reply_got = 0;
            while reply_got < len {
                self.b.poll(now, &mut self.db);
                self.a.poll(now, &mut self.da);
                let mut tcp = self.a.tcp(&client);
                while let Ok(n @ 1..) = tcp.recv_slice(&mut self.rx_buf[reply_got..len]) {
                    reply_got += n;
                }
            }
            self.poll_until_quiet();
            assert_eq!(&self.rx_buf[..len], &self.reply_buf[..len]);
            self.client = Some(client);
            self.server = Some(server);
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
            if let Some(s) = self.server.take() {
                self.b.abort(s).unwrap();
            }
            if let Some(c) = self.client.take() {
                self.a.abort(c).unwrap();
            }
            self.poll_until_quiet();

            let mut listener = self.b.tcp_listen_with(80, |o| o.ack_delay = None).unwrap();
            let client = self
                .a
                .tcp_connect_with(server_end(), port, |o| o.ack_delay = None)
                .unwrap();

            let now = Instant::from_millis(self.now);
            let mut server = None;
            while server.is_none() || !self.a.tcp(&client).status().unwrap().may_send {
                self.a.poll(now, &mut self.da);
                self.b.poll(now, &mut self.db);
                if server.is_none() {
                    server = self.b.accept(&mut listener).unwrap();
                }
            }
            let server = server.expect("accepted");
            // The one row is the connection's: the listener holds none.
            self.b.close(listener).unwrap();
            assert_eq!(
                self.a.tcp(&client).send_slice(&self.tx_buf[..len]).unwrap(),
                len
            );
            let mut got = 0;
            while got < len {
                self.a.poll(now, &mut self.da);
                self.b.poll(now, &mut self.db);
                self.read_server(&server, &mut got, len);
            }
            assert_eq!(&self.rx_buf[..len], &self.tx_buf[..len]);

            self.a.tcp(&client).shutdown().unwrap();
            self.poll_until_quiet();
            self.b.tcp(&server).shutdown().unwrap();
            self.poll_until_quiet();
            assert_eq!(
                self.b.tcp(&server).status().unwrap().state,
                tcp::State::Closed
            );
            assert_eq!(
                self.a.tcp(&client).status().unwrap().state,
                tcp::State::TimeWait
            );
            self.client = Some(client);
            self.server = Some(server);
        }

        /// Single UDP datagram of `len` bytes, verified byte-for-byte.
        pub fn udp_one(&mut self, len: usize) {
            self.now += 1;
            self.a
                .udp(&self.ua)
                .send_slice(&self.tx_buf[..len], udp_end())
                .unwrap();
            self.poll_until_quiet();
            let (n, _) = self
                .b
                .udp(&self.ub)
                .recv_slice(&mut self.rx_buf[..len])
                .unwrap();
            assert_eq!(n, len);
            assert_eq!(&self.rx_buf[..len], &self.tx_buf[..len]);
        }

        /// Burst of `count` UDP datagrams of `len` bytes each, queued
        /// together, polled once, and verified in order.
        pub fn udp_burst(&mut self, count: usize, len: usize) {
            self.now += 1;
            let to = UdpMetadata::from(udp_end());
            {
                let mut udp = self.a.udp(&self.ua);
                for i in 0..count {
                    let off = i * len;
                    udp.send_slice(&self.tx_buf[off..off + len], to).unwrap();
                }
            }
            self.poll_until_quiet();
            let mut udp = self.b.udp(&self.ub);
            for i in 0..count {
                let off = i * len;
                let (n, _) = udp.recv_slice(&mut self.rx_buf[..len]).unwrap();
                assert_eq!(n, len);
                assert_eq!(&self.rx_buf[..len], &self.tx_buf[off..off + len]);
            }
        }

        /// Sustained stream with deterministic adjacent-packet reordering.
        pub fn stream_reordered(&mut self, total: usize) {
            let (client, server) = self.ends();
            self.now += 1;
            let now = Instant::from_millis(self.now);
            let mut sent = 0;
            let mut recv = 0;
            while recv < total {
                if sent < total {
                    sent += self
                        .a
                        .tcp(&client)
                        .send_slice(&self.tx_buf[sent..total])
                        .unwrap();
                }
                self.a.poll(now, &mut self.da);
                {
                    let mut link = self.db.rx.borrow_mut();
                    let pairs = link.queue.len() / 2;
                    for p in 0..pairs {
                        link.queue.swap(2 * p, 2 * p + 1);
                    }
                }
                self.b.poll(now, &mut self.db);
                self.read_server(&server, &mut recv, total);
            }
            self.poll_until_quiet();
            assert_eq!(&self.rx_buf[..total], &self.tx_buf[..total]);
            self.client = Some(client);
            self.server = Some(server);
        }

        /// Sustained stream with deterministic mid-burst packet drop & recovery.
        pub fn stream_loss_recovery(&mut self, total: usize) {
            let (client, server) = self.ends();
            self.now += 1;
            let mut sent = 0;
            let mut recv = 0;
            let mut dropped = false;
            while recv < total {
                let now = Instant::from_millis(self.now);
                if sent < total {
                    sent += self
                        .a
                        .tcp(&client)
                        .send_slice(&self.tx_buf[sent..total])
                        .unwrap();
                }
                self.a.poll(now, &mut self.da);
                if !dropped {
                    let mut link = self.db.rx.borrow_mut();
                    if link.queue.len() >= 2
                        && let Some(pkt) = link.queue.pop_front()
                    {
                        link.spare.push(pkt);
                        dropped = true;
                    }
                }
                self.b.poll(now, &mut self.db);
                self.read_server(&server, &mut recv, total);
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
            self.client = Some(client);
            self.server = Some(server);
        }
    }
}

/// The same workloads on the interface and the socket set's own calls.
mod raw {

    use super::support::{Fixed, limits, sockets, tune};
    use fictionet_net::iface::{Config, Interface, OwnedSocketSet, TcpHandle, UdpHandle};
    use fictionet_net::socket::tcp;
    use fictionet_net::socket::udp::UdpTo;
    use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint};

    super::pipe::pipe!(fictionet_net, 128);

    fn iface(device: &mut Pipe, last: u8) -> Interface {
        let hardware = match device.medium {
            Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last])),
            Medium::Ip => HardwareAddress::Ip,
        };
        let config = Config::fixed(hardware);
        let mut iface = Interface::new(config, device, Instant::from_millis(0)).unwrap();
        iface
            .update_ip_addrs(|addrs| {
                addrs
                    .push(IpCidr::new(IpAddress::v4(10, 0, 0, last), 24).unwrap())
                    .unwrap();
            })
            .unwrap();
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

    /// The server's address and TCP port.
    const fn server_end() -> IpEndpoint {
        IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 80)
    }

    pub struct World {
        a: Interface,
        b: Interface,
        da: Pipe,
        db: Pipe,
        sa: OwnedSocketSet,
        sb: OwnedSocketSet,
        client: TcpHandle,
        server: TcpHandle,
        ua: UdpHandle,
        ub: UdpHandle,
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
            let mut sa = sockets(&limits(1, 1, 65535, 1, 16, 16384), &a);
            let mut sb = sockets(&limits(2, 1, 65535, 1, 16, 16384), &b);

            let server = sb.add_tcp().unwrap();
            tune(sb.tcp_mut(), server, |o| o.ack_delay = None);
            if connect {
                sb.tcp_mut().listen(server, 80.into()).unwrap();
            }

            let client = sa.add_tcp().unwrap();
            tune(sa.tcp_mut(), client, |o| o.ack_delay = None);

            let ua = sa.add_udp().unwrap();
            sa.udp_mut().bind(ua, 5000.into()).unwrap();

            let ub = sb.add_udp().unwrap();
            sb.udp_mut().bind(ub, 5001.into()).unwrap();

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
                    .tcp_mut()
                    .connect(
                        world.client,
                        world.a.context(),
                        server_end().into(),
                        10000.into(),
                    )
                    .unwrap();
                for _ in 0..4 {
                    world.poll_until_quiet();
                }
                assert!(
                    world.sa.tcp().status(world.client).unwrap().may_send,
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
                if self.da.rx.borrow().queue.is_empty() && self.db.rx.borrow().queue.is_empty() {
                    return;
                }
            }
        }

        /// Reads what the server's socket holds into `rx_buf[*got..end]`,
        /// inline at each call as the loop it stands for.
        #[allow(clippy::inline_always, reason = "the loop it stands for is inline")]
        #[inline(always)]
        fn read_server(&mut self, got: &mut usize, end: usize) {
            let tcp = self.sb.tcp_mut();
            while let Ok(n @ 1..) = tcp.recv_slice(self.server, &mut self.rx_buf[*got..end]) {
                *got += n;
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
                    let tcp = self.sa.tcp_mut();
                    sent += tcp
                        .send_slice(self.client, &self.tx_buf[sent..total])
                        .unwrap();
                }
                self.a.poll(now, &mut self.da, &mut self.sa);
                self.b.poll(now, &mut self.db, &mut self.sb);
                self.read_server(&mut recv, total);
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
                    .tcp_mut()
                    .send_slice(self.client, &self.tx_buf[..len])
                    .unwrap(),
                len
            );
            let mut request_got = 0;
            while request_got < len {
                self.a.poll(now, &mut self.da, &mut self.sa);
                self.b.poll(now, &mut self.db, &mut self.sb);
                self.read_server(&mut request_got, len);
            }
            assert_eq!(&self.rx_buf[..len], &self.tx_buf[..len]);
            assert_eq!(
                self.sb
                    .tcp_mut()
                    .send_slice(self.server, &self.reply_buf[..len])
                    .unwrap(),
                len
            );
            let mut reply_got = 0;
            while reply_got < len {
                self.b.poll(now, &mut self.db, &mut self.sb);
                self.a.poll(now, &mut self.da, &mut self.sa);
                let tcp = self.sa.tcp_mut();
                while let Ok(n @ 1..) =
                    tcp.recv_slice(self.client, &mut self.rx_buf[reply_got..len])
                {
                    reply_got += n;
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
            self.sb.tcp_mut().abort(self.server).unwrap();
            self.sa.tcp_mut().abort(self.client).unwrap();
            self.poll_until_quiet();

            self.sb.tcp_mut().listen(self.server, 80.into()).unwrap();
            self.sa
                .tcp_mut()
                .connect(
                    self.client,
                    self.a.context(),
                    server_end().into(),
                    port.into(),
                )
                .unwrap();

            let now = Instant::from_millis(self.now);
            while !self.sa.tcp().status(self.client).unwrap().may_send
                || !self.sb.tcp().status(self.server).unwrap().may_recv
            {
                self.a.poll(now, &mut self.da, &mut self.sa);
                self.b.poll(now, &mut self.db, &mut self.sb);
            }
            assert_eq!(
                self.sa
                    .tcp_mut()
                    .send_slice(self.client, &self.tx_buf[..len])
                    .unwrap(),
                len
            );
            let mut got = 0;
            while got < len {
                self.a.poll(now, &mut self.da, &mut self.sa);
                self.b.poll(now, &mut self.db, &mut self.sb);
                self.read_server(&mut got, len);
            }
            assert_eq!(&self.rx_buf[..len], &self.tx_buf[..len]);

            self.sa.tcp_mut().close(self.client).unwrap();
            self.poll_until_quiet();
            self.sb.tcp_mut().close(self.server).unwrap();
            self.poll_until_quiet();
            assert_eq!(
                self.sb.tcp().status(self.server).unwrap().state,
                tcp::State::Closed
            );
            assert_eq!(
                self.sa.tcp().status(self.client).unwrap().state,
                tcp::State::TimeWait
            );
        }

        /// Single UDP datagram of `len` bytes, verified byte-for-byte.
        pub fn udp_one(&mut self, len: usize) {
            self.now += 1;
            let to = UdpTo::from(IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 5001));
            self.sa
                .udp_mut()
                .send_slice(self.ua, &self.tx_buf[..len], &to)
                .unwrap();
            self.poll_until_quiet();
            let (n, _) = self
                .sb
                .udp_mut()
                .recv_slice(self.ub, &mut self.rx_buf[..len])
                .unwrap();
            assert_eq!(n, len);
            assert_eq!(&self.rx_buf[..len], &self.tx_buf[..len]);
        }

        /// Burst of `count` UDP datagrams of `len` bytes each, queued
        /// together, polled once, and verified in order.
        pub fn udp_burst(&mut self, count: usize, len: usize) {
            self.now += 1;
            let to = UdpTo::from(IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 5001));
            {
                let udp = self.sa.udp_mut();
                for i in 0..count {
                    let off = i * len;
                    udp.send_slice(self.ua, &self.tx_buf[off..off + len], &to)
                        .unwrap();
                }
            }
            self.poll_until_quiet();
            let udp = self.sb.udp_mut();
            for i in 0..count {
                let off = i * len;
                let (n, _) = udp.recv_slice(self.ub, &mut self.rx_buf[..len]).unwrap();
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
                    let tcp = self.sa.tcp_mut();
                    sent += tcp
                        .send_slice(self.client, &self.tx_buf[sent..total])
                        .unwrap();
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
                self.read_server(&mut recv, total);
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
                    let tcp = self.sa.tcp_mut();
                    sent += tcp
                        .send_slice(self.client, &self.tx_buf[sent..total])
                        .unwrap();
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
                self.read_server(&mut recv, total);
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

const STACKS: [&str; 3] = ["smoltcp", "fictionet", "fictionet-raw"];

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
        if stack == "fictionet-raw" {
            let mut world = raw::World::new(medium, true);
            bench.run(|| world.stream(bytes));
        } else {
            let mut world = ours::World::new(medium, true);
            bench.run(|| world.stream(bytes));
        }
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
    } else if stack == "fictionet-raw" {
        let mut world = raw::World::new(fictionet_net::phy::Medium::Ip, true);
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
    } else if stack == "fictionet-raw" {
        let mut world = raw::World::new(fictionet_net::phy::Medium::Ip, false);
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
        if stack == "fictionet-raw" {
            let mut world = raw::World::new(medium, false);
            bench.run(|| world.udp_one(len));
        } else {
            let mut world = ours::World::new(medium, false);
            bench.run(|| world.udp_one(len));
        }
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
    } else if stack == "fictionet-raw" {
        let mut world = raw::World::new(fictionet_net::phy::Medium::Ip, false);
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
    } else if stack == "fictionet-raw" {
        let mut world = raw::World::new(fictionet_net::phy::Medium::Ip, true);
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
    } else if stack == "fictionet-raw" {
        let mut world = raw::World::new(fictionet_net::phy::Medium::Ip, true);
        world.stream(16 * 1024);
        bench.run(|| world.stream_loss_recovery(16 * 1024));
    } else {
        let mut world = ours::World::new(fictionet_net::phy::Medium::Ip, true);
        world.stream(16 * 1024);
        bench.run(|| world.stream_loss_recovery(16 * 1024));
    }
}
