//! The same program on smoltcp 0.14.0 and on this crate, instructions per
//! call: `smol` and `ours`, the same steps written once for each crate's
//! socket calls. `ours` runs on a `Net`.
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
//! - `last rows`: `segment` or four full segments on each of the last
//!   connections of 256, all written before the poll, per connection. Here
//!   a walk that starts at the first row reads many idle rows for each
//!   segment. On this crate only.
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
mod smol_pipe;
mod support;

fn main() {
    fictionet_bench_support::main();
}

mod smol {

    use smoltcp::iface::{Config, Interface, SocketHandle, SocketSet};
    use smoltcp::socket::{tcp, udp};
    use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr};

    super::smol_pipe::pipe!(1024);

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

    use super::support::SECRETS;
    use fictionet_core::{Address, Cidr, Endpoint};
    use fictionet_net::address::{EthernetAddress, HardwareAddress};
    use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
    use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
    use fictionet_net::{Net, OwnedNet, TcpStream, UdpSocket};

    super::pipe::pipe!(1024);

    const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(65535).send_bytes(65535);
    const UDP: UdpBuffers = UdpBuffers::new().datagrams(8).bytes(8192);

    /// A net with places for `n` TCP sockets and one UDP socket.
    fn net(device: &mut Pipe, last: u8, n: usize) -> OwnedNet {
        let hardware = match device.medium {
            Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last])),
            Medium::Ip => HardwareAddress::Ip,
        };
        let mut net = Net::builder(hardware, SECRETS)
            .tcp_capacity(n)
            .udp_capacity(1)
            .build(device, Instant::from_millis(0))
            .unwrap();
        net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, last]), 24).unwrap()])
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
            let mut a = net(&mut da, 1, n);
            let mut b = net(&mut db, 2, n);
            let mut listeners = Vec::new();
            for _ in 0..n {
                listeners.push(
                    b.listen(80, 1, TCP, TcpOptions::new().ack_delay(None))
                        .unwrap(),
                );
            }
            let mut clients = Vec::new();
            for i in 0..n {
                let remote = Endpoint::new(Address::V4([10, 0, 0, 2]), 80);
                let c = a
                    .connect(
                        remote,
                        10000 + i as u16,
                        TCP,
                        TcpOptions::new().ack_delay(None),
                    )
                    .unwrap();
                clients.push(c);
            }
            let ua = a.bind_udp(5000, UDP, UdpOptions::new()).unwrap();
            let ub = b.bind_udp(5001, UDP, UdpOptions::new()).unwrap();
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
                data: vec![7; 4 * 1460],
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
                    while let Ok(n @ 1..) = self.b.tcp_mut(s).recv(&mut self.sink) {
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
            let sent = self.a.tcp_mut(&self.clients[c]).send(&self.data[..len]);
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

        /// One write of `len` octets on each of the `busy` last
        /// connections, carried to the end.
        pub fn last_rows(&mut self, busy: usize, len: usize) -> usize {
            self.now += 1;
            for c in &self.clients[self.clients.len() - busy..] {
                let sent = self.a.tcp_mut(c).send(&self.data[..len]);
                assert_eq!(sent.unwrap(), len);
            }
            self.settle()
        }

        /// One 64-octet datagram from client to server, read.
        pub fn datagram(&mut self) -> usize {
            self.now += 1;
            let to = Endpoint::new(Address::V4([10, 0, 0, 2]), 5001);
            self.a
                .udp_mut(&self.udp.0)
                .send_to(&self.data[..64], to)
                .unwrap();
            self.settle();
            let (n, _) = self
                .b
                .udp_mut(&self.udp.1)
                .recv_from(&mut self.sink)
                .unwrap();
            n
        }
    }
}

#[cfg(not(feature = "bench-lwip"))]
const STACKS: [&str; 2] = ["smoltcp", "fictionet"];

#[cfg(feature = "bench-lwip")]
const STACKS: [&str; 3] = ["smoltcp", "fictionet", "lwip"];

/// lwIP 2.1.3's program, in C (`benches/lwip/bench.c`).
#[cfg(feature = "bench-lwip")]
#[allow(
    unsafe_code,
    reason = "calls into lwIP's C program: plain values, no pointers"
)]
mod lwip {
    #[link(name = "lwip_against", kind = "static")]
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
        let mut world = ours::World::new(n, medium);
        bench.run(|| assert_eq!(world.segment(len), len));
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

#[divan::bench(args = [(1, 64), (1, 4 * 1460), (128, 64), (128, 4 * 1460)])]
fn last_rows(bencher: Bencher<'_, '_>, (busy, len): (usize, usize)) {
    let mut world = ours::World::new(256, fictionet_net::phy::Medium::Ip);
    Bench::new(bencher)
        .case(format!("last rows N=256 busy={busy} len={len} fictionet"))
        .items(busy)
        .steady_state()
        .run(|| assert_eq!(world.last_rows(busy, len), busy * len));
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
    } else {
        let mut world = ours::World::new(1, fictionet_net::phy::Medium::Ip);
        bench.run(|| assert_eq!(world.datagram(), 64));
    }
}

#[divan::bench(args = STACKS)]
fn ethernet(bencher: Bencher<'_, '_>, stack: &str) {
    tcp_row(bencher, stack, "ethernet", 1, 64, true);
}
