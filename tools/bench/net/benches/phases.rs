//! Diagnostic: instructions per phase of one call. The `-ours` modes run
//! on a `Net`, the `-raw` modes on the interface and the socket set's own
//! calls.
#![allow(warnings, clippy::all, clippy::pedantic, clippy::nursery)]

mod pipe;
mod support;

mod smol {

    use super::support::Fixed;
    use smoltcp::iface::{Config, Interface, SocketHandle, SocketSet};
    use smoltcp::socket::{tcp, udp};
    use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr};

    super::pipe::pipe!(smoltcp, 1024);

    fn iface(device: &mut Pipe, last: u8) -> Interface {
        let hardware = match device.medium {
            Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last])),
            _ => HardwareAddress::Ip,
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

    /// The two interfaces, their sockets, and the clock.
    pub struct World {
        a: Interface,
        b: Interface,
        da: Pipe,
        db: Pipe,
        sa: SocketSet<'static>,
        sb: SocketSet<'static>,
        clients: Vec<SocketHandle>,
        servers: Vec<SocketHandle>,
        udp: Option<(SocketHandle, SocketHandle)>,
        now: i64,
        next: usize,
        data: Vec<u8>,
        sink: Vec<u8>,
    }

    impl World {
        /// `n` TCP connections, open, and a UDP socket on each side,
        /// on a link of `medium`.
        pub fn new(n: usize, medium: Medium) -> Self {
            let (mut da, mut db) = pipes(medium);
            let a = iface(&mut da, 1);
            let b = iface(&mut db, 2);
            let mut sa = SocketSet::new(Vec::with_capacity(n + 1));
            let mut sb = SocketSet::new(Vec::with_capacity(n + 1));
            let mut world_servers = Vec::new();
            for _ in 0..n {
                let mut s = tcp::Socket::new(
                    tcp::SocketBuffer::new(vec![0; 65535]),
                    tcp::SocketBuffer::new(vec![0; 65535]),
                );
                s.set_ack_delay(None);
                s.listen(80).unwrap();
                world_servers.push(sb.add(s));
            }
            let mut world = World {
                a,
                b,
                da,
                db,
                sa: SocketSet::new(vec![]),
                sb: SocketSet::new(vec![]),
                clients: Vec::new(),
                servers: world_servers,
                udp: None,
                now: 0,
                next: 0,
                data: vec![7; 1460],
                sink: vec![0; 65535],
            };
            for i in 0..n {
                let mut s = tcp::Socket::new(
                    tcp::SocketBuffer::new(vec![0; 65535]),
                    tcp::SocketBuffer::new(vec![0; 65535]),
                );
                s.set_ack_delay(None);
                s.connect(
                    world.a.context(),
                    (IpAddress::v4(10, 0, 0, 2), 80),
                    10000 + i as u16,
                )
                .unwrap();
                world.clients.push(sa.add(s));
            }
            let meta = || vec![udp::PacketMetadata::EMPTY; 8];
            let mut ua = udp::Socket::new(
                udp::PacketBuffer::new(meta(), vec![0; 8192]),
                udp::PacketBuffer::new(meta(), vec![0; 8192]),
            );
            ua.bind(5000).unwrap();
            let mut ub = udp::Socket::new(
                udp::PacketBuffer::new(meta(), vec![0; 8192]),
                udp::PacketBuffer::new(meta(), vec![0; 8192]),
            );
            ub.bind(5001).unwrap();
            world.udp = Some((sa.add(ua), sb.add(ub)));
            world.sa = sa;
            world.sb = sb;
            for _ in 0..4 {
                world.settle();
            }
            for c in &world.clients {
                assert!(world.sa.get::<tcp::Socket<'_>>(*c).may_send(), "connected");
            }
            world
        }

        /// Polls both sides until the link is empty; reads what the
        /// server sockets received. Gives the octets read.
        fn settle(&mut self) -> usize {
            let now = Instant::from_millis(self.now);
            let mut read = 0;
            loop {
                self.a.poll(now, &mut self.da, &mut self.sa);
                self.b.poll(now, &mut self.db, &mut self.sb);
                for s in &self.servers {
                    let socket = self.sb.get_mut::<tcp::Socket<'_>>(*s);
                    while socket.can_recv() {
                        read += socket.recv_slice(&mut self.sink).unwrap();
                    }
                }
                if self.da.rx.borrow().queue.is_empty() && self.db.rx.borrow().queue.is_empty() {
                    return read;
                }
            }
        }

        /// One write of `len` octets on the next connection, carried
        /// to the end.
        pub fn segment(&mut self, len: usize) -> usize {
            let c = self.clients[self.next];
            self.next = (self.next + 1) % self.clients.len();
            self.now += 1;
            let socket = self.sa.get_mut::<tcp::Socket<'_>>(c);
            assert_eq!(socket.send_slice(&self.data[..len]).unwrap(), len);
            let r = self.settle();
            if r != len && std::env::var("TRACE").is_ok() {
                eprintln!(
                    "{} client {:?}",
                    self.now,
                    self.sa.get::<tcp::Socket<'_>>(c)
                );
                eprintln!(
                    "server {:?}",
                    self.sb.get::<tcp::Socket<'_>>(self.servers[0])
                );
            }
            r
        }

        /// `segment`, with `mark(phase)` called after each phase.
        pub fn segment_phases(&mut self, len: usize, mark: &mut dyn FnMut(usize)) -> usize {
            let c = self.clients[self.next];
            self.next = (self.next + 1) % self.clients.len();
            self.now += 1;
            let socket = self.sa.get_mut::<tcp::Socket<'_>>(c);
            assert_eq!(socket.send_slice(&self.data[..len]).unwrap(), len);
            mark(0);
            let now = Instant::from_millis(self.now);
            let mut read = 0;
            let mut round = 0;
            loop {
                self.a.poll(now, &mut self.da, &mut self.sa);
                mark(1 + 3 * round);
                self.b.poll(now, &mut self.db, &mut self.sb);
                mark(2 + 3 * round);
                for s in &self.servers {
                    let socket = self.sb.get_mut::<tcp::Socket<'_>>(*s);
                    while socket.can_recv() {
                        read += socket.recv_slice(&mut self.sink).unwrap();
                    }
                }
                mark(3 + 3 * round);
                round += 1;
                if self.da.rx.borrow().queue.is_empty() && self.db.rx.borrow().queue.is_empty() {
                    return read;
                }
            }
        }

        /// `segment`, printing each packet put on the link.
        pub fn segment_trace(&mut self, len: usize) {
            let c = self.clients[self.next];
            self.next = (self.next + 1) % self.clients.len();
            self.now += 1;
            let socket = self.sa.get_mut::<tcp::Socket<'_>>(c);
            assert_eq!(socket.send_slice(&self.data[..len]).unwrap(), len);
            let now = Instant::from_millis(self.now);
            let show = |who: &str, link: &Shared| {
                for p in link.borrow().queue.iter() {
                    let ihl = ((p[0] & 15) as usize) * 4;
                    let off = ((p[ihl + 12] >> 4) as usize) * 4;
                    println!(
                        "  {who}: {} octets on the wire, TCP header {} (options {}), payload {}, flags {:#04x}, window {}",
                        p.len(),
                        off,
                        off - 20,
                        p.len() - ihl - off,
                        p[ihl + 13],
                        u16::from_be_bytes([p[ihl + 14], p[ihl + 15]])
                    );
                }
            };
            let mut round = 1;
            loop {
                self.a.poll(now, &mut self.da, &mut self.sa);
                println!(" round {round} after a.poll");
                show("a -> b", &self.db.rx);
                self.b.poll(now, &mut self.db, &mut self.sb);
                println!(" round {round} after b.poll");
                show("b -> a", &self.da.rx);
                let mut read = 0;
                for s in &self.servers {
                    let socket = self.sb.get_mut::<tcp::Socket<'_>>(*s);
                    while socket.can_recv() {
                        read += socket.recv_slice(&mut self.sink).unwrap();
                    }
                }
                println!(" round {round} server read {read}");
                round += 1;
                if self.da.rx.borrow().queue.is_empty() && self.db.rx.borrow().queue.is_empty() {
                    return;
                }
            }
        }

        /// One idle poll of each side: nothing to do.
        pub fn idle(&mut self, mark: &mut dyn FnMut(usize)) {
            let now = Instant::from_millis(self.now);
            self.a.poll(now, &mut self.da, &mut self.sa);
            mark(0);
            self.b.poll(now, &mut self.db, &mut self.sb);
            mark(1);
        }

        pub fn datagram_phases(&mut self, mark: &mut dyn FnMut(usize)) -> usize {
            let (ua, ub) = self.udp.unwrap();
            self.now += 1;
            let to = (IpAddress::v4(10, 0, 0, 2), 5001);
            self.sa
                .get_mut::<udp::Socket<'_>>(ua)
                .send_slice(&self.data[..64], to)
                .unwrap();
            mark(0);
            let now = Instant::from_millis(self.now);
            let mut round = 0;
            loop {
                self.a.poll(now, &mut self.da, &mut self.sa);
                mark(1 + 3 * round);
                self.b.poll(now, &mut self.db, &mut self.sb);
                mark(2 + 3 * round);
                round += 1;
                if self.da.rx.borrow().queue.is_empty() && self.db.rx.borrow().queue.is_empty() {
                    break;
                }
            }
            let (n, _) = self
                .sb
                .get_mut::<udp::Socket<'_>>(ub)
                .recv_slice(&mut self.sink)
                .unwrap();
            mark(15);
            n
        }

        /// One 64-octet datagram from client to server, read.
        pub fn datagram(&mut self) -> usize {
            let (ua, ub) = self.udp.unwrap();
            self.now += 1;
            let to = (IpAddress::v4(10, 0, 0, 2), 5001);
            self.sa
                .get_mut::<udp::Socket<'_>>(ua)
                .send_slice(&self.data[..64], to)
                .unwrap();
            self.settle();
            let (n, _) = self
                .sb
                .get_mut::<udp::Socket<'_>>(ub)
                .recv_slice(&mut self.sink)
                .unwrap();
            n
        }
    }
}

mod ours {

    use super::support::{net_config, net_limits};
    use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint};
    use fictionet_net::{Limits, Net, OwnedNet, TcpStream, UdpSocket};

    super::pipe::pipe!(fictionet_net, 1024);

    fn net(device: &mut Pipe, last: u8, limits: Limits) -> OwnedNet {
        let hardware = match device.medium {
            Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last])),
            _ => HardwareAddress::Ip,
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

    /// The two nets, their sockets, and the clock.
    pub struct World {
        a: OwnedNet,
        b: OwnedNet,
        da: Pipe,
        db: Pipe,
        clients: Vec<TcpStream>,
        servers: Vec<TcpStream>,
        udp: (UdpSocket, UdpSocket),
        now: i64,
        next: usize,
        data: Vec<u8>,
        sink: Vec<u8>,
    }

    impl World {
        /// `n` TCP connections, open, and a UDP socket on each side,
        /// on a link of `medium`.
        pub fn new(n: usize, medium: Medium) -> Self {
            let (mut da, mut db) = pipes(medium);
            let mut a = net(&mut da, 1, net_limits(n, 65535, 1, 8, 8192));
            let mut b = net(&mut db, 2, net_limits(n, 65535, 1, 8, 8192));
            let mut listeners = Vec::new();
            for _ in 0..n {
                listeners.push(b.tcp_listen_with(80, |o| o.ack_delay = None).unwrap());
            }
            let mut clients = Vec::new();
            for i in 0..n {
                let remote = IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 80);
                let c = a
                    .tcp_connect_with(remote, 10000 + i as u16, |o| o.ack_delay = None)
                    .unwrap();
                clients.push(c);
            }
            let ua = a.udp_bind(5000).unwrap();
            let ub = b.udp_bind(5001).unwrap();
            let mut world = Self {
                a,
                b,
                da,
                db,
                clients,
                servers: Vec::new(),
                udp: (ua, ub),
                now: 0,
                next: 0,
                data: vec![7; 1460],
                sink: vec![0; 65535],
            };
            for _ in 0..4 {
                world.settle();
            }
            // Each listener's row is its connection now; with every row
            // taken, none listens again.
            for mut l in listeners {
                let s = world.b.accept(&mut l).unwrap().expect("accepted");
                world.servers.push(s);
                world.b.close(l).unwrap();
            }
            for c in &world.clients {
                assert!(world.a.tcp(c).status().unwrap().may_send, "connected");
            }
            world
        }

        /// Polls both sides until the link is empty; reads what the
        /// server sockets received. Gives the octets read.
        fn settle(&mut self) -> usize {
            let now = Instant::from_millis(self.now);
            let mut read = 0;
            loop {
                self.a.poll(now, &mut self.da);
                self.b.poll(now, &mut self.db);
                for s in &self.servers {
                    while let Ok(n @ 1..) = self.b.tcp(s).recv_slice(&mut self.sink) {
                        read += n;
                    }
                }
                if self.da.rx.borrow().queue.is_empty() && self.db.rx.borrow().queue.is_empty() {
                    return read;
                }
            }
        }

        /// One write of `len` octets on the next connection, carried
        /// to the end.
        pub fn segment(&mut self, len: usize) -> usize {
            let c = self.next;
            self.next = (self.next + 1) % self.clients.len();
            self.now += 1;
            let sent = self.a.tcp(&self.clients[c]).send_slice(&self.data[..len]);
            assert_eq!(sent.unwrap(), len);
            let r = self.settle();
            if r != len && std::env::var("TRACE").is_ok() {
                eprintln!(
                    "{} client {:?}",
                    self.now,
                    self.a.tcp(&self.clients[c]).status()
                );
                eprintln!("server {:?}", self.b.tcp(&self.servers[0]).status());
            }
            r
        }

        /// `segment`, with `mark(phase)` called after each phase.
        pub fn segment_phases(&mut self, len: usize, mark: &mut dyn FnMut(usize)) -> usize {
            let c = self.next;
            self.next = (self.next + 1) % self.clients.len();
            self.now += 1;
            assert_eq!(
                self.a
                    .tcp(&self.clients[c])
                    .send_slice(&self.data[..len])
                    .unwrap(),
                len
            );
            mark(0);
            let now = Instant::from_millis(self.now);
            let mut read = 0;
            let mut round = 0;
            loop {
                self.a.poll(now, &mut self.da);
                mark(1 + 3 * round);
                self.b.poll(now, &mut self.db);
                mark(2 + 3 * round);
                for s in &self.servers {
                    while let Ok(n @ 1..) = self.b.tcp(s).recv_slice(&mut self.sink) {
                        read += n;
                    }
                }
                mark(3 + 3 * round);
                round += 1;
                if self.da.rx.borrow().queue.is_empty() && self.db.rx.borrow().queue.is_empty() {
                    return read;
                }
            }
        }

        /// `segment`, printing each packet put on the link.
        pub fn segment_trace(&mut self, len: usize) {
            let c = self.next;
            self.next = (self.next + 1) % self.clients.len();
            self.now += 1;
            assert_eq!(
                self.a
                    .tcp(&self.clients[c])
                    .send_slice(&self.data[..len])
                    .unwrap(),
                len
            );
            let now = Instant::from_millis(self.now);
            let show = |who: &str, link: &Shared| {
                for p in link.borrow().queue.iter() {
                    let ihl = ((p[0] & 15) as usize) * 4;
                    let off = ((p[ihl + 12] >> 4) as usize) * 4;
                    println!(
                        "  {who}: {} octets on the wire, TCP header {} (options {}), payload {}, flags {:#04x}, window {}",
                        p.len(),
                        off,
                        off - 20,
                        p.len() - ihl - off,
                        p[ihl + 13],
                        u16::from_be_bytes([p[ihl + 14], p[ihl + 15]])
                    );
                }
            };
            let mut round = 1;
            loop {
                self.a.poll(now, &mut self.da);
                println!(" round {round} after a.poll");
                show("a -> b", &self.db.rx);
                self.b.poll(now, &mut self.db);
                println!(" round {round} after b.poll");
                show("b -> a", &self.da.rx);
                let mut read = 0;
                for s in &self.servers {
                    while let Ok(n @ 1..) = self.b.tcp(s).recv_slice(&mut self.sink) {
                        read += n;
                    }
                }
                println!(" round {round} server read {read}");
                round += 1;
                if self.da.rx.borrow().queue.is_empty() && self.db.rx.borrow().queue.is_empty() {
                    return;
                }
            }
        }

        /// One idle poll of each side: nothing to do.
        pub fn idle(&mut self, mark: &mut dyn FnMut(usize)) {
            let now = Instant::from_millis(self.now);
            self.a.poll(now, &mut self.da);
            mark(0);
            self.b.poll(now, &mut self.db);
            mark(1);
        }

        pub fn datagram_phases(&mut self, mark: &mut dyn FnMut(usize)) -> usize {
            self.now += 1;
            let to = IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 5001);
            self.a
                .udp(&self.udp.0)
                .send_slice(&self.data[..64], to)
                .unwrap();
            mark(0);
            let now = Instant::from_millis(self.now);
            let mut round = 0;
            loop {
                self.a.poll(now, &mut self.da);
                mark(1 + 3 * round);
                self.b.poll(now, &mut self.db);
                mark(2 + 3 * round);
                round += 1;
                if self.da.rx.borrow().queue.is_empty() && self.db.rx.borrow().queue.is_empty() {
                    break;
                }
            }
            let (n, _) = self.b.udp(&self.udp.1).recv_slice(&mut self.sink).unwrap();
            mark(15);
            n
        }

        /// One 64-octet datagram from client to server, read.
        pub fn datagram(&mut self) -> usize {
            self.now += 1;
            let to = IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 5001);
            self.a
                .udp(&self.udp.0)
                .send_slice(&self.data[..64], to)
                .unwrap();
            self.settle();
            let (n, _) = self.b.udp(&self.udp.1).recv_slice(&mut self.sink).unwrap();
            n
        }
    }
}

/// The same steps on the interface and the socket set's own calls.
mod raw {

    use super::support::{Fixed, limits, sockets, tune};
    use fictionet_net::iface::{Config, Interface, OwnedSocketSet, TcpHandle, UdpHandle};
    use fictionet_net::socket::udp::UdpTo;
    use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint};

    super::pipe::pipe!(fictionet_net, 1024);

    fn iface(device: &mut Pipe, last: u8) -> Interface {
        let hardware = match device.medium {
            Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last])),
            _ => HardwareAddress::Ip,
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

    /// The two interfaces, their sockets, and the clock.
    pub struct World {
        a: Interface,
        b: Interface,
        da: Pipe,
        db: Pipe,
        sa: OwnedSocketSet,
        sb: OwnedSocketSet,
        clients: Vec<TcpHandle>,
        servers: Vec<TcpHandle>,
        udp: (UdpHandle, UdpHandle),
        now: i64,
        next: usize,
        data: Vec<u8>,
        sink: Vec<u8>,
    }

    impl World {
        /// `n` TCP connections, open, and a UDP socket on each side,
        /// on a link of `medium`.
        pub fn new(n: usize, medium: Medium) -> Self {
            let (mut da, mut db) = pipes(medium);
            let mut a = iface(&mut da, 1);
            let b = iface(&mut db, 2);
            let mut sa = sockets(&limits(1, n, 65535, 1, 8, 8192), &a);
            let mut sb = sockets(&limits(2, n, 65535, 1, 8, 8192), &b);
            let mut servers = Vec::new();
            for _ in 0..n {
                let s = sb.add_tcp().unwrap();
                tune(sb.tcp_mut(), s, |o| o.ack_delay = None);
                sb.tcp_mut().listen(s, 80.into()).unwrap();
                servers.push(s);
            }
            let mut clients = Vec::new();
            for i in 0..n {
                let s = sa.add_tcp().unwrap();
                tune(sa.tcp_mut(), s, |o| o.ack_delay = None);
                let remote = IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 80);
                sa.tcp_mut()
                    .connect(s, a.context(), remote.into(), (10000 + i as u16).into())
                    .unwrap();
                clients.push(s);
            }
            let ua = sa.add_udp().unwrap();
            sa.udp_mut().bind(ua, 5000.into()).unwrap();
            let ub = sb.add_udp().unwrap();
            sb.udp_mut().bind(ub, 5001.into()).unwrap();
            let mut world = World {
                a,
                b,
                da,
                db,
                sa,
                sb,
                clients,
                servers,
                udp: (ua, ub),
                now: 0,
                next: 0,
                data: vec![7; 1460],
                sink: vec![0; 65535],
            };
            for _ in 0..4 {
                world.settle();
            }
            for c in &world.clients {
                assert!(world.sa.tcp().status(*c).unwrap().may_send, "connected");
            }
            world
        }

        /// Polls both sides until the link is empty; reads what the
        /// server sockets received. Gives the octets read.
        fn settle(&mut self) -> usize {
            let now = Instant::from_millis(self.now);
            let mut read = 0;
            loop {
                self.a.poll(now, &mut self.da, &mut self.sa);
                self.b.poll(now, &mut self.db, &mut self.sb);
                let tcp = self.sb.tcp_mut();
                for s in &self.servers {
                    while let Ok(n @ 1..) = tcp.recv_slice(*s, &mut self.sink) {
                        read += n;
                    }
                }
                if self.da.rx.borrow().queue.is_empty() && self.db.rx.borrow().queue.is_empty() {
                    return read;
                }
            }
        }

        /// One write of `len` octets on the next connection, carried
        /// to the end.
        pub fn segment(&mut self, len: usize) -> usize {
            let c = self.clients[self.next];
            self.next = (self.next + 1) % self.clients.len();
            self.now += 1;
            let tcp = self.sa.tcp_mut();
            assert_eq!(tcp.send_slice(c, &self.data[..len]).unwrap(), len);
            let r = self.settle();
            if r != len && std::env::var("TRACE").is_ok() {
                eprintln!("{} client {:?}", self.now, self.sa.tcp().status(c));
                eprintln!("server {:?}", self.sb.tcp().status(self.servers[0]));
            }
            r
        }

        /// `segment`, with `mark(phase)` called after each phase.
        pub fn segment_phases(&mut self, len: usize, mark: &mut dyn FnMut(usize)) -> usize {
            let c = self.clients[self.next];
            self.next = (self.next + 1) % self.clients.len();
            self.now += 1;
            let tcp = self.sa.tcp_mut();
            assert_eq!(tcp.send_slice(c, &self.data[..len]).unwrap(), len);
            mark(0);
            let now = Instant::from_millis(self.now);
            let mut read = 0;
            let mut round = 0;
            loop {
                self.a.poll(now, &mut self.da, &mut self.sa);
                mark(1 + 3 * round);
                self.b.poll(now, &mut self.db, &mut self.sb);
                mark(2 + 3 * round);
                let tcp = self.sb.tcp_mut();
                for s in &self.servers {
                    while let Ok(n @ 1..) = tcp.recv_slice(*s, &mut self.sink) {
                        read += n;
                    }
                }
                mark(3 + 3 * round);
                round += 1;
                if self.da.rx.borrow().queue.is_empty() && self.db.rx.borrow().queue.is_empty() {
                    return read;
                }
            }
        }

        /// `segment`, printing each packet put on the link.
        pub fn segment_trace(&mut self, len: usize) {
            let c = self.clients[self.next];
            self.next = (self.next + 1) % self.clients.len();
            self.now += 1;
            let tcp = self.sa.tcp_mut();
            assert_eq!(tcp.send_slice(c, &self.data[..len]).unwrap(), len);
            let now = Instant::from_millis(self.now);
            let show = |who: &str, link: &Shared| {
                for p in link.borrow().queue.iter() {
                    let ihl = ((p[0] & 15) as usize) * 4;
                    let off = ((p[ihl + 12] >> 4) as usize) * 4;
                    println!(
                        "  {who}: {} octets on the wire, TCP header {} (options {}), payload {}, flags {:#04x}, window {}",
                        p.len(),
                        off,
                        off - 20,
                        p.len() - ihl - off,
                        p[ihl + 13],
                        u16::from_be_bytes([p[ihl + 14], p[ihl + 15]])
                    );
                }
            };
            let mut round = 1;
            loop {
                self.a.poll(now, &mut self.da, &mut self.sa);
                println!(" round {round} after a.poll");
                show("a -> b", &self.db.rx);
                self.b.poll(now, &mut self.db, &mut self.sb);
                println!(" round {round} after b.poll");
                show("b -> a", &self.da.rx);
                let mut read = 0;
                let tcp = self.sb.tcp_mut();
                for s in &self.servers {
                    while let Ok(n @ 1..) = tcp.recv_slice(*s, &mut self.sink) {
                        read += n;
                    }
                }
                println!(" round {round} server read {read}");
                round += 1;
                if self.da.rx.borrow().queue.is_empty() && self.db.rx.borrow().queue.is_empty() {
                    return;
                }
            }
        }

        /// One idle poll of each side: nothing to do.
        pub fn idle(&mut self, mark: &mut dyn FnMut(usize)) {
            let now = Instant::from_millis(self.now);
            self.a.poll(now, &mut self.da, &mut self.sa);
            mark(0);
            self.b.poll(now, &mut self.db, &mut self.sb);
            mark(1);
        }

        pub fn datagram_phases(&mut self, mark: &mut dyn FnMut(usize)) -> usize {
            let (ua, ub) = self.udp;
            self.now += 1;
            let to = UdpTo::from(IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 5001));
            self.sa
                .udp_mut()
                .send_slice(ua, &self.data[..64], &to)
                .unwrap();
            mark(0);
            let now = Instant::from_millis(self.now);
            let mut round = 0;
            loop {
                self.a.poll(now, &mut self.da, &mut self.sa);
                mark(1 + 3 * round);
                self.b.poll(now, &mut self.db, &mut self.sb);
                mark(2 + 3 * round);
                round += 1;
                if self.da.rx.borrow().queue.is_empty() && self.db.rx.borrow().queue.is_empty() {
                    break;
                }
            }
            let (n, _) = self.sb.udp_mut().recv_slice(ub, &mut self.sink).unwrap();
            mark(15);
            n
        }

        /// One 64-octet datagram from client to server, read.
        pub fn datagram(&mut self) -> usize {
            let (ua, ub) = self.udp;
            self.now += 1;
            let to = UdpTo::from(IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 5001));
            self.sa
                .udp_mut()
                .send_slice(ua, &self.data[..64], &to)
                .unwrap();
            self.settle();
            let (n, _) = self.sb.udp_mut().recv_slice(ub, &mut self.sink).unwrap();
            n
        }
    }
}

use fictionet_bench_support::Counter;

const P: usize = 16;

struct Marks {
    counter: Counter,
    last: u64,
    sums: [u64; P],
    hits: [u64; P],
}

impl Marks {
    fn new() -> Self {
        let counter = Counter::open().expect("perf counter");
        counter.enable();
        let last = counter.read().instructions;
        Self {
            counter,
            last,
            sums: [0; P],
            hits: [0; P],
        }
    }
    fn clear(&mut self) {
        self.sums = [0; P];
        self.hits = [0; P];
    }
    fn start(&mut self) {
        self.last = self.counter.read().instructions;
    }
    fn mark(&mut self, phase: usize) {
        let now = self.counter.read().instructions;
        self.sums[phase] += now - self.last;
        self.hits[phase] += 1;
        self.last = self.counter.read().instructions;
    }
    fn print(&self, title: &str, names: &[&str], calls: u64, overhead: u64) {
        println!(
            "== {title} (instructions per call, {calls} calls, counter overhead {overhead} per mark removed)"
        );
        let mut total = 0.0;
        for p in 0..P {
            if self.hits[p] == 0 {
                continue;
            }
            let per = (self.sums[p] as f64 - (overhead * self.hits[p]) as f64) / calls as f64;
            total += per;
            println!(
                "  {:<34} {:>9.1}   ({} per call)",
                names.get(p).copied().unwrap_or("?"),
                per,
                self.hits[p] as f64 / calls as f64
            );
        }
        println!("  {:<34} {:>9.1}", "total", total);
    }
}

fn overhead() -> u64 {
    let mut m = Marks::new();
    for _ in 0..1000 {
        m.start();
        m.mark(0);
    }
    m.clear();
    for _ in 0..1000 {
        m.start();
        m.mark(0);
    }
    m.sums[0] / 1000
}

const SEG: [&str; 16] = [
    "send_slice",
    "a.poll #1 (sends data)",
    "b.poll #1 (data in, ACK out)",
    "server recv_slice",
    "a.poll #2 (ACK in)",
    "b.poll #2 (nothing)",
    "server read #2 (nothing)",
    "a.poll #3",
    "b.poll #3",
    "read #3",
    "",
    "",
    "",
    "",
    "",
    "",
];
const UDP: [&str; 16] = [
    "send_slice",
    "a.poll #1 (sends)",
    "b.poll #1 (receives)",
    "",
    "a.poll #2",
    "b.poll #2",
    "",
    "",
    "",
    "",
    "",
    "",
    "",
    "",
    "",
    "recv_slice",
];

fn main() {
    let which = std::env::args().nth(1).unwrap_or_default();
    let n: usize = std::env::var("N")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(1);
    let len: usize = std::env::var("LEN")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(64);
    let calls: u64 = std::env::var("CALLS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(20000);
    let over = overhead();
    match which.as_str() {
        // tight loops for perf record
        "trace" => {
            println!("smoltcp len={len}");
            let mut w = smol::World::new(n, smoltcp::phy::Medium::Ip);
            for _ in 0..100 {
                w.segment(len);
            }
            w.segment_trace(len);
            println!("fictionet len={len}");
            let mut w = ours::World::new(n, fictionet_net::phy::Medium::Ip);
            for _ in 0..100 {
                w.segment(len);
            }
            w.segment_trace(len);
            println!("fictionet-raw len={len}");
            let mut w = raw::World::new(n, fictionet_net::phy::Medium::Ip);
            for _ in 0..100 {
                w.segment(len);
            }
            w.segment_trace(len);
        }
        "loop-ours" => {
            let mut w = ours::World::new(n, fictionet_net::phy::Medium::Ip);
            for _ in 0..calls {
                assert_eq!(w.segment(len), len);
            }
        }
        "loop-raw" => {
            let mut w = raw::World::new(n, fictionet_net::phy::Medium::Ip);
            for _ in 0..calls {
                assert_eq!(w.segment(len), len);
            }
        }
        "idle-raw" => {
            let mut w = raw::World::new(n, fictionet_net::phy::Medium::Ip);
            for _ in 0..calls {
                w.idle(&mut |_| {});
            }
        }
        "loop-eth-raw" => {
            let mut w = raw::World::new(n, fictionet_net::phy::Medium::Ethernet);
            for _ in 0..calls {
                assert_eq!(w.segment(len), len);
            }
        }
        "loop-udp-raw" => {
            let mut w = raw::World::new(n, fictionet_net::phy::Medium::Ip);
            for _ in 0..calls {
                assert_eq!(w.datagram(), 64);
            }
        }
        "loop-smol" => {
            let mut w = smol::World::new(n, smoltcp::phy::Medium::Ip);
            for _ in 0..calls {
                assert_eq!(w.segment(len), len);
            }
        }
        "idle-ours" => {
            let mut w = ours::World::new(n, fictionet_net::phy::Medium::Ip);
            for _ in 0..calls {
                w.idle(&mut |_| {});
            }
        }
        "loop-udp-smol" => {
            let mut w = smol::World::new(n, smoltcp::phy::Medium::Ip);
            for _ in 0..calls {
                assert_eq!(w.datagram(), 64);
            }
        }
        "loop-eth-ours" => {
            let mut w = ours::World::new(n, fictionet_net::phy::Medium::Ethernet);
            for _ in 0..calls {
                assert_eq!(w.segment(len), len);
            }
        }
        "loop-eth-smol" => {
            let mut w = smol::World::new(n, smoltcp::phy::Medium::Ethernet);
            for _ in 0..calls {
                assert_eq!(w.segment(len), len);
            }
        }
        "loop-udp-ours" => {
            let mut w = ours::World::new(n, fictionet_net::phy::Medium::Ip);
            for _ in 0..calls {
                assert_eq!(w.datagram(), 64);
            }
        }
        _ => {
            let mut m = Marks::new();
            for stack in ["smoltcp", "fictionet", "fictionet-raw"] {
                macro_rules! go {
                    ($w:ident) => {{
                        for _ in 0..1000 {
                            $w.segment(len);
                        }
                        m.clear();
                        for _ in 0..calls {
                            m.start();
                            $w.segment_phases(len, &mut |p| m.mark(p));
                        }
                        m.print(
                            &format!("{stack} segment N={n} len={len}"),
                            &SEG,
                            calls,
                            over,
                        );
                        m.clear();
                        for _ in 0..calls {
                            m.start();
                            $w.idle(&mut |p| m.mark(p));
                        }
                        m.print(
                            &format!("{stack} idle polls N={n}"),
                            &["a.poll idle", "b.poll idle"],
                            calls,
                            over,
                        );
                        for _ in 0..1000 {
                            $w.datagram();
                        }
                        m.clear();
                        for _ in 0..calls {
                            m.start();
                            $w.datagram_phases(&mut |p| m.mark(p));
                        }
                        m.print(&format!("{stack} udp"), &UDP, calls, over);
                    }};
                }
                if stack == "smoltcp" {
                    let mut w = smol::World::new(n, smoltcp::phy::Medium::Ip);
                    go!(w);
                } else if stack == "fictionet-raw" {
                    let mut w = raw::World::new(n, fictionet_net::phy::Medium::Ip);
                    go!(w);
                } else {
                    let mut w = ours::World::new(n, fictionet_net::phy::Medium::Ip);
                    go!(w);
                }
            }
        }
    }
}
