//! The same program on smoltcp 0.14.0 and on this crate, instructions per
//! call: `smol` and `ours`, the same steps written once for each crate's
//! socket calls. `ours` runs on a `Net`; `raw` (rows `fictionet-raw`) runs
//! the same steps on the interface and the socket set's own calls.
//!
//! Two interfaces, a client and a server, joined by an in-memory IP link
//! (MTU 1500, every checksum written and checked). Each socket's ACK delay
//! is set to none, the only one this crate's engine does, so both stacks
//! acknowledge every segment at once. One call:
//!
//! - `segment`: the client writes 64 octets on one connection; both
//!   interfaces are polled until the link is empty: the data segment, its
//!   delivery and read on the server, and the acknowledgment back.
//! - `bulk`: the same with 1460 octets, one full segment.
//! - `many N=16` and `many N=256`: `segment` over N open connections, the
//!   next one each call.
//! - `udp`: the client sends one 64-octet datagram, the server reads it.
//! - `ethernet`: `segment` with the two interfaces on an in-memory Ethernet
//!   link instead (MTU 1514, the frame's header included), each with its
//!   own Ethernet address, so the link layer runs under IP on both stacks.
//!
//! Every call is checked to allocate nothing on either stack once the
//! first has run.
//!
//! With the `bench-lwip` feature, lwIP 2.1.3 runs the same program too
//! (`benches/lwip/bench.c`, its raw API with `NO_SYS=1`): one lwIP with the
//! two ends as two interfaces, as lwIP keeps its state in globals. lwIP has
//! no setting for no delayed ACK; its server asks for each ACK at once.

use divan::Bencher;
use fictionet_bench_support::Bench;

mod pipe;
mod support;

fn main() {
    fictionet_bench_support::main();
}

mod smol {

    use super::support::Fixed;
    use smoltcp::iface::{Config, Interface, SocketHandle, SocketSet};
    use smoltcp::socket::{tcp, udp};
    use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr};

    super::pipe::pipe!(smoltcp, 1024);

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
            let mut world = Self {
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

/// The same program on the interface and the socket set's own calls.
mod raw {

    use super::support::{Fixed, limits, sockets, tune};
    use fictionet_net::iface::{Config, Interface, OwnedSocketSet, TcpHandle, UdpHandle};
    use fictionet_net::socket::udp::UdpTo;
    use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint};

    super::pipe::pipe!(fictionet_net, 1024);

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
            let mut world = Self {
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

#[cfg(not(feature = "bench-lwip"))]
const STACKS: [&str; 3] = ["smoltcp", "fictionet", "fictionet-raw"];

#[cfg(feature = "bench-lwip")]
const STACKS: [&str; 4] = ["smoltcp", "fictionet", "fictionet-raw", "lwip"];

/// lwIP 2.1.3's program, in C (`benches/lwip/bench.c`).
#[cfg(feature = "bench-lwip")]
#[allow(
    unsafe_code,
    reason = "calls into lwIP's C program: plain values, no pointers"
)]
mod lwip {
    unsafe extern "C" {
        fn lwip_bench_new(n: i32, ethernet: i32) -> i32;
        fn lwip_bench_segment(len: usize) -> usize;
        fn lwip_bench_datagram() -> usize;
    }

    /// Opens lwIP's two ends with `n` connections; lwIP holds them.
    pub fn open(n: usize, ethernet: bool) {
        // SAFETY: plain values; lwIP is driven from this thread only.
        let r = unsafe { lwip_bench_new(n as i32, i32::from(ethernet)) };
        assert_eq!(r, 0, "lwIP: every connection open");
    }

    /// One write of `len` octets on the next connection, carried to the end.
    pub fn segment(len: usize) -> usize {
        // SAFETY: plain values.
        unsafe { lwip_bench_segment(len) }
    }

    /// One 64-octet datagram, read.
    pub fn datagram() -> usize {
        // SAFETY: no arguments.
        unsafe { lwip_bench_datagram() }
    }
}

fn tcp_row(bencher: Bencher<'_, '_>, stack: &str, row: &str, n: usize, len: usize, ethernet: bool) {
    let bench = Bench::new(bencher)
        .case(format!("{row} {stack}"))
        .items(1)
        .steady_state();
    #[cfg(feature = "bench-lwip")]
    if stack == "lwip" {
        lwip::open(n, ethernet);
        bench.run(|| assert_eq!(lwip::segment(len), len));
        return;
    }
    if stack == "smoltcp" {
        let medium = if ethernet {
            smoltcp::phy::Medium::Ethernet
        } else {
            smoltcp::phy::Medium::Ip
        };
        let mut world = smol::World::new(n, medium);
        bench.run(|| assert_eq!(world.segment(len), len));
    } else {
        let medium = if ethernet {
            fictionet_net::phy::Medium::Ethernet
        } else {
            fictionet_net::phy::Medium::Ip
        };
        if stack == "fictionet-raw" {
            let mut world = raw::World::new(n, medium);
            bench.run(|| assert_eq!(world.segment(len), len));
        } else {
            let mut world = ours::World::new(n, medium);
            bench.run(|| assert_eq!(world.segment(len), len));
        }
    }
}

#[divan::bench(args = STACKS)]
fn segment(bencher: Bencher<'_, '_>, stack: &str) {
    tcp_row(bencher, stack, "segment", 1, 64, false);
}

#[divan::bench(args = STACKS)]
fn bulk(bencher: Bencher<'_, '_>, stack: &str) {
    tcp_row(bencher, stack, "bulk", 1, 1460, false);
}

#[divan::bench(args = STACKS)]
fn many_16(bencher: Bencher<'_, '_>, stack: &str) {
    tcp_row(bencher, stack, "many N=16", 16, 64, false);
}

#[divan::bench(args = STACKS)]
fn many_256(bencher: Bencher<'_, '_>, stack: &str) {
    tcp_row(bencher, stack, "many N=256", 256, 64, false);
}

#[divan::bench(args = STACKS)]
fn udp(bencher: Bencher<'_, '_>, stack: &str) {
    let bench = Bench::new(bencher)
        .case(format!("udp {stack}"))
        .items(1)
        .steady_state();
    #[cfg(feature = "bench-lwip")]
    if stack == "lwip" {
        lwip::open(1, false);
        bench.run(|| assert_eq!(lwip::datagram(), 64));
        return;
    }
    if stack == "smoltcp" {
        let mut world = smol::World::new(1, smoltcp::phy::Medium::Ip);
        bench.run(|| assert_eq!(world.datagram(), 64));
    } else if stack == "fictionet-raw" {
        let mut world = raw::World::new(1, fictionet_net::phy::Medium::Ip);
        bench.run(|| assert_eq!(world.datagram(), 64));
    } else {
        let mut world = ours::World::new(1, fictionet_net::phy::Medium::Ip);
        bench.run(|| assert_eq!(world.datagram(), 64));
    }
}

#[divan::bench(args = STACKS)]
fn ethernet(bencher: Bencher<'_, '_>, stack: &str) {
    tcp_row(bencher, stack, "ethernet", 1, 64, true);
}
