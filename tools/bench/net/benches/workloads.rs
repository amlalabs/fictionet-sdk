//! Broader single-connection workloads on upstream `smoltcp 0.14.0` and on
//! `fictionet_net`: `smol` and `ours`, the same steps written once for each
//! crate's socket calls, leaving `against` untouched as the fixed
//! regression yardstick.
//!
//! Every workload:
//! - Uses identical MTU (1500 IP / 1514 Ethernet), checksums ON, and default
//!   TCP Timestamps ON on Fictionet.
//! - Verifies exact payload bytes delivered on both stacks.
//! - Checks zero heap allocations in steady state via `Bench::steady_state()`,
//!   where a net on the heap opens no socket.

use divan::Bencher;
use fictionet_bench_support::Bench;

mod pipe;
mod smol_pipe;
mod support;

/// The workloads run on a `Net` (`ours`, rows `fictionet`).
fn main() {
    fictionet_bench_support::main();
}

mod smol {

    use smoltcp::iface::{Config, Interface, SocketHandle, SocketSet};
    use smoltcp::socket::{tcp, udp};
    use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr};

    super::smol_pipe::pipe!(128);

    fn iface(device: &mut Pipe, last: u8) -> Interface {
        let hardware = match device.medium {
            Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last])),
            Medium::Ip => HardwareAddress::Ip,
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

    use super::support::SECRETS;
    use fictionet_core::{Address, Cidr, Endpoint};
    use fictionet_net::address::{EthernetAddress, HardwareAddress};
    use fictionet_net::error::SendError;
    use fictionet_net::socket::tcp;
    use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
    use fictionet_net::{Net, OwnedNet, TcpStream, UdpMetadata, UdpSocket};

    super::pipe::pipe!(128);

    const TCP: tcp::TcpBuffers = tcp::TcpBuffers::new()
        .receive_bytes(65535)
        .send_bytes(65535);
    const UDP: UdpBuffers = UdpBuffers::new().datagrams(16).bytes(16384);

    fn net(device: &mut Pipe, last: u8) -> OwnedNet {
        let hardware = match device.medium {
            Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last])),
            Medium::Ip => HardwareAddress::Ip,
        };
        let mut net = Net::builder(hardware, SECRETS)
            .tcp_capacity(1)
            .udp_capacity(1)
            .build(device, Instant::from_millis(0))
            .unwrap();
        net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, last]), 24).unwrap()])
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
    const fn server_end() -> Endpoint {
        Endpoint::new(Address::V4([10, 0, 0, 2]), 80)
    }

    /// The server's address and UDP port.
    const fn udp_end() -> Endpoint {
        Endpoint::new(Address::V4([10, 0, 0, 2]), 5001)
    }

    /// Reads what the server's socket holds into `rx[*got..end]`, inline at
    /// each call as the loop it stands for.
    #[allow(clippy::inline_always, reason = "the loop it stands for is inline")]
    #[inline(always)]
    fn read(b: &mut OwnedNet, server: &TcpStream, rx: &mut [u8], got: &mut usize, end: usize) {
        let mut tcp = b.tcp_mut(server);
        while let Ok(n @ 1..) = tcp.recv(&mut rx[*got..end]) {
            *got += n;
        }
    }

    /// Sends what fits of `tx[*sent..end]`, inline at each call as [`read`] is.
    #[allow(clippy::inline_always, reason = "the call it stands for is inline")]
    #[inline(always)]
    fn send(a: &mut OwnedNet, client: &TcpStream, tx: &[u8], sent: &mut usize, end: usize) {
        match a.tcp_mut(client).send(&tx[*sent..end]) {
            Ok(n) => *sent += n,
            Err(SendError::WouldBlock) => {}
            Err(e) => panic!("{e}"),
        }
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
            let mut a = net(&mut da, 1);
            let mut b = net(&mut db, 2);
            let ua = a.bind_udp(5000, UDP, UdpOptions::new()).unwrap();
            let ub = b.bind_udp(5001, UDP, UdpOptions::new()).unwrap();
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
                let mut listener = world
                    .b
                    .listen(80, 1, TCP, tcp::TcpOptions::new().ack_delay(None))
                    .unwrap();
                let client = world
                    .a
                    .connect(
                        server_end(),
                        10000,
                        TCP,
                        tcp::TcpOptions::new().ack_delay(None),
                    )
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

        /// Sustained streaming of `total` bytes from client to server,
        /// verifying exact byte equality.
        pub fn stream(&mut self, total: usize) {
            let (Some(client), Some(server)) = (&self.client, &self.server) else {
                panic!("connected")
            };
            self.now += 1;
            let mut sent = 0;
            let mut recv = 0;
            let now = Instant::from_millis(self.now);
            while recv < total {
                if sent < total {
                    send(&mut self.a, client, &self.tx_buf, &mut sent, total);
                }
                self.a.poll(now, &mut self.da);
                self.b.poll(now, &mut self.db);
                read(&mut self.b, server, &mut self.rx_buf, &mut recv, total);
            }
            self.poll_until_quiet();
            assert_eq!(&self.rx_buf[..total], &self.tx_buf[..total]);
        }

        /// Bidirectional RPC ping-pong: client sends `len` bytes, server
        /// reads and verifies, server replies `len` bytes, client reads
        /// and verifies.
        pub fn rpc_pingpong(&mut self, len: usize) {
            let (Some(client), Some(server)) = (&self.client, &self.server) else {
                panic!("connected")
            };
            self.now += 1;
            let now = Instant::from_millis(self.now);
            assert_eq!(
                self.a.tcp_mut(client).send(&self.tx_buf[..len]).unwrap(),
                len
            );
            let mut request_got = 0;
            while request_got < len {
                self.a.poll(now, &mut self.da);
                self.b.poll(now, &mut self.db);
                read(&mut self.b, server, &mut self.rx_buf, &mut request_got, len);
            }
            assert_eq!(&self.rx_buf[..len], &self.tx_buf[..len]);
            assert_eq!(
                self.b.tcp_mut(server).send(&self.reply_buf[..len]).unwrap(),
                len
            );
            let mut reply_got = 0;
            while reply_got < len {
                self.b.poll(now, &mut self.db);
                self.a.poll(now, &mut self.da);
                let mut tcp = self.a.tcp_mut(client);
                while let Ok(n @ 1..) = tcp.recv(&mut self.rx_buf[reply_got..len]) {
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
            if let Some(s) = self.server.take() {
                self.b.abort(s).unwrap();
            }
            if let Some(c) = self.client.take() {
                self.a.abort(c).unwrap();
            }
            self.poll_until_quiet();

            let mut listener = self
                .b
                .listen(80, 1, TCP, tcp::TcpOptions::new().ack_delay(None))
                .unwrap();
            let client = self
                .a
                .connect(
                    server_end(),
                    port,
                    TCP,
                    tcp::TcpOptions::new().ack_delay(None),
                )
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
                self.a.tcp_mut(&client).send(&self.tx_buf[..len]).unwrap(),
                len
            );
            let mut got = 0;
            while got < len {
                self.a.poll(now, &mut self.da);
                self.b.poll(now, &mut self.db);
                read(&mut self.b, &server, &mut self.rx_buf, &mut got, len);
            }
            assert_eq!(&self.rx_buf[..len], &self.tx_buf[..len]);

            self.a.tcp_mut(&client).shutdown().unwrap();
            self.poll_until_quiet();
            self.b.tcp_mut(&server).shutdown().unwrap();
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
                .udp_mut(&self.ua)
                .send_to(&self.tx_buf[..len], udp_end())
                .unwrap();
            self.poll_until_quiet();
            let (n, _) = self
                .b
                .udp_mut(&self.ub)
                .recv_from(&mut self.rx_buf[..len])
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
                let mut udp = self.a.udp_mut(&self.ua);
                for i in 0..count {
                    let off = i * len;
                    udp.send_to(&self.tx_buf[off..off + len], to).unwrap();
                }
            }
            self.poll_until_quiet();
            let mut udp = self.b.udp_mut(&self.ub);
            for i in 0..count {
                let off = i * len;
                let (n, _) = udp.recv_from(&mut self.rx_buf[..len]).unwrap();
                assert_eq!(n, len);
                assert_eq!(&self.rx_buf[..len], &self.tx_buf[off..off + len]);
            }
        }

        /// Sustained stream with deterministic adjacent-packet reordering.
        pub fn stream_reordered(&mut self, total: usize) {
            let (Some(client), Some(server)) = (&self.client, &self.server) else {
                panic!("connected")
            };
            self.now += 1;
            let now = Instant::from_millis(self.now);
            let mut sent = 0;
            let mut recv = 0;
            while recv < total {
                if sent < total {
                    send(&mut self.a, client, &self.tx_buf, &mut sent, total);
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
                read(&mut self.b, server, &mut self.rx_buf, &mut recv, total);
            }
            self.poll_until_quiet();
            assert_eq!(&self.rx_buf[..total], &self.tx_buf[..total]);
        }

        /// Sustained stream with deterministic mid-burst packet drop & recovery.
        pub fn stream_loss_recovery(&mut self, total: usize) {
            let (Some(client), Some(server)) = (&self.client, &self.server) else {
                panic!("connected")
            };
            self.now += 1;
            let mut sent = 0;
            let mut recv = 0;
            let mut dropped = false;
            while recv < total {
                let now = Instant::from_millis(self.now);
                if sent < total {
                    send(&mut self.a, client, &self.tx_buf, &mut sent, total);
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
                read(&mut self.b, server, &mut self.rx_buf, &mut recv, total);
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

/// On the heap, a socket of ours takes its memory when it opens and gives it
/// back when it is over. The `lent` bench is the same work in memory the net has
/// from the start.
#[divan::bench(args = STACKS)]
fn tcp_lifecycle(bencher: Bencher<'_, '_>, stack: &str) {
    let bench = Bench::new(bencher)
        .case(format!("tcp_lifecycle {stack}"))
        .items(1);
    if stack == "smoltcp" {
        let mut world = smol::World::new(smoltcp::phy::Medium::Ip, false);
        bench.steady_state().run(|| world.lifecycle(256));
    } else {
        let mut world = ours::World::new(fictionet_net::phy::Medium::Ip, false);
        bench.gives_back().run(|| world.lifecycle(256));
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
