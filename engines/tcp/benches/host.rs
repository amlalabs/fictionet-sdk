//! Routing cost per segment as the number of connections grows.
//!
//! `lookup`: finding a connection's row from its socket pair, with N
//! connections: the host's keyed hash index against core's `Table::find`,
//! a scan of every row. Each call looks up every one of the N pairs once.
//!
//! `segment`: one 64-octet segment end to end on one of N established
//! connections, round robin: the sender's write, the segment to the
//! receiver, its delivery, and the acknowledgment back. Fictionet runs two
//! `TcpHost`s, one for each end, handing each other decoded segments.
//! smoltcp runs one `Interface` over its loopback device (MTU 65535,
//! checksums off) with N client and N server sockets in one `SocketSet`,
//! polled until it has nothing left to do. Fictionet's segments skip the
//! IPv4 and TCP codecs; smoltcp's loopback skips checksums. Both costs are
//! the same for every N, so the growth with N is the routing.

use std::collections::VecDeque;
use std::hint::black_box;
use std::rc::Rc;

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_core::byte_stream::octets::Octets;
use fictionet_core::endpoints::{Binding, One};
use fictionet_core::net::Address;
use fictionet_core::{Matches, SM, Source, Stream, Table, Time};
use fictionet_engine_tcp::host::index::Hashed;
use fictionet_engine_tcp::host::{
    Answer, Command, Config, Incoming, Ip, IpInput, IpOutput as Output, Settings, Socket,
    SocketPair, TcpHost, World,
};
use fictionet_engine_tcp::{Arrival, Command as Call, IpOutput, Notice, Route};
use smoltcp::iface::{Config as InterfaceConfig, Interface, SocketHandle, SocketSet};
use smoltcp::phy::{Loopback, Medium};
use smoltcp::socket::tcp;
use smoltcp::time::Instant;
use smoltcp::wire::{HardwareAddress, IpAddress, IpCidr};

fn main() {
    std::thread::Builder::new()
        .stack_size(1 << 31)
        .spawn(fictionet_bench_support::main)
        .expect("thread")
        .join()
        .expect("benchmarks ran");
}

const A: Address = Address::V4(0x0a00_0001);
const B: Address = Address::V4(0x0a00_0002);

fn pair(i: usize) -> SocketPair {
    let port = u16::try_from(10000 + i).expect("a port");
    SocketPair {
        local: Socket {
            address: B,
            port: 80,
        },
        remote: Socket { address: A, port },
    }
}

// ---- lookup

struct Same(SocketPair);

impl Matches<SocketPair> for Same {
    fn matches(&self, key: &SocketPair) -> bool {
        key.same(&self.0)
    }
}

/// Every pair found in the hashed index once; the sum of their rows.
fn hashed<const H: usize>(index: &Hashed<H>, pairs: &[SocketPair]) -> usize {
    let mut sum = 0;
    for p in pairs {
        sum += index.find(p).unwrap_or(usize::MAX);
    }
    sum
}

/// Every pair found by core's table scan once; the sum of their rows.
fn scan<const M: usize>(table: &Table<SocketPair, (), M>, pairs: &[SocketPair]) -> usize {
    let mut sum = 0;
    for p in pairs {
        sum += table.find(&Same(*p)).unwrap_or(usize::MAX);
    }
    sum
}

fn lookup<const M: usize, const H: usize>(bencher: Bencher<'_, '_>, name: &str) {
    let mut index =
        Hashed::<H>::empty(M, 0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210).expect("fits");
    let mut table: Table<SocketPair, (), M> = Table::new();
    let pairs: Vec<SocketPair> = (0..M).map(pair).collect();
    for (row, p) in pairs.iter().enumerate() {
        assert!(index.insert(p, row));
        assert_eq!(table.insert(*p, ()).ok(), Some(row));
    }
    let expected: usize = (0..M).sum();
    assert_eq!(hashed(&index, &pairs), expected);
    assert_eq!(scan(&table, &pairs), expected);
    let bench = Bench::new(bencher)
        .case(format!("{name} N={M}"))
        .items(M)
        .steady_state();
    if name == "hashed" {
        bench.run(|| hashed(black_box(&index), black_box(&pairs)));
    } else {
        bench.run(|| scan(black_box(&table), black_box(&pairs)));
    }
}

#[divan::bench(args = ["hashed", "scan"])]
fn lookup_16(bencher: Bencher<'_, '_>, name: &str) {
    lookup::<16, 32>(bencher, name);
}

#[divan::bench(args = ["hashed", "scan"])]
fn lookup_256(bencher: Bencher<'_, '_>, name: &str) {
    lookup::<256, 512>(bencher, name);
}

#[divan::bench(args = ["hashed", "scan"])]
fn lookup_4096(bencher: Bencher<'_, '_>, name: &str) {
    lookup::<4096, 8192>(bencher, name);
}

// ---- segment: Fictionet

#[derive(Clone)]
struct Buf(Rc<[u8]>);

impl AsRef<[u8]> for Buf {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl AsMut<[u8]> for Buf {
    fn as_mut(&mut self) -> &mut [u8] {
        Rc::get_mut(&mut self.0).map_or(&mut [], |bytes| bytes)
    }
}

#[derive(Clone)]
struct Heap;

impl World<Buf> for Heap {
    fn buffer(&mut self, len: usize) -> Buf {
        Buf(Rc::from(vec![0u8; len]))
    }
    fn option_octets(&self, _: &Option<Route>) -> u32 {
        0
    }
}

struct Net(Address);

impl Ip for Net {
    fn directed_broadcast(&self, _: &Address) -> bool {
        false
    }
    fn is_local(&self, address: &Address) -> bool {
        address.same(&self.0)
    }
    fn source(&self, _: &Address, _: u8) -> Option<Address> {
        Some(self.0)
    }
    fn max_sizes(&self, _: &Address, _: &Address, _: u8) -> (usize, usize) {
        (1480, 1480)
    }
}

type Host<const M: usize, const H: usize> =
    TcpHost<Net, Buf, 1, M, Heap, H, 4, 16, 65, 4096, 64, 48, 32, 48>;

/// The wire: segments waiting, taken in order. Kept across calls.
struct Feed<'a, T>(&'a mut VecDeque<T>);

impl<T> Source<T> for Feed<'_, T> {
    fn next(&mut self) -> Option<T> {
        self.0.pop_front()
    }
}

struct Pair<const M: usize, const H: usize> {
    client: Box<Host<M, H>>,
    server: Box<Host<M, H>>,
    pairs: Vec<SocketPair>,
    now: u64,
    next: usize,
    text: Buf,
    to_server: VecDeque<IpInput<Buf>>,
    to_client: VecDeque<IpInput<Buf>>,
}

fn host<const M: usize, const H: usize>(address: Address, seed: u8) -> Box<Host<M, H>> {
    let settings = Settings {
        config: fictionet_engine_tcp::Config {
            send_capacity: 4096,
            receive_capacity: 4096,
            nagle: false,
            timestamps_enabled: false,
            sack_enabled: false,
            ecn_enabled: false,
            scale_enabled: false,
            ..fictionet_engine_tcp::Config::default()
        },
        world: Heap,
    };
    let config = Config {
        ephemeral_low: 10000,
        ephemeral_high: 65535,
        reset_closed: true,
        recovery: false,
        ttl: 64,
    };
    let mut entropy = Stream::new([seed; 32]);
    Box::new(TcpHost::new(config, Net(address), settings, &mut entropy).expect("valid"))
}

fn command<const M: usize, const H: usize>(
    h: &mut Host<M, H>,
    now: u64,
    c: Command<Buf>,
) -> Answer {
    let mut one = One(Some(c));
    let _ = SM::<Command<Buf>>::step(h, Time(now), &mut one);
    Source::<Answer>::next(h).expect("an answer")
}

fn wire(sent: Output<Buf>) -> Option<IpInput<Buf>> {
    let Output::Send { pair, request, .. } = sent else {
        return None;
    };
    match request {
        IpOutput::Send(out) => Some(IpInput::Segment(Incoming {
            source: pair.local.address,
            destination: pair.remote.address,
            source_port: pair.local.port,
            destination_port: pair.remote.port,
            arrival: Arrival {
                segment: out.segment,
                broadcast_destination: false,
                source_valid: true,
                more: false,
                ce: false,
                return_route: None,
            },
        })),
        _ => None,
    }
}

impl<const M: usize, const H: usize> Pair<M, H> {
    fn new() -> Self {
        let mut client = host::<M, H>(A, 1);
        let mut server = host::<M, H>(B, 2);
        let listening = command(
            &mut server,
            0,
            Command::Bind {
                address: None,
                port: 80,
                backlog: u16::try_from(M).unwrap_or(u16::MAX),
            },
        );
        assert!(matches!(listening, Answer::Bound { result: Ok(_), .. }));
        let mut pairs = Vec::new();
        for _ in 0..M {
            let remote = Socket {
                address: B,
                port: 80,
            };
            match command(
                &mut client,
                0,
                Command::Connect {
                    address: None,
                    port: 0,
                    remote,
                },
            ) {
                Answer::Connected(Ok(p)) => pairs.push(p),
                _ => panic!("connect"),
            }
        }
        let mut this = Self {
            client,
            server,
            pairs,
            now: 0,
            next: 0,
            text: Buf(Rc::from(vec![7u8; 64])),
            to_server: VecDeque::with_capacity(64),
            to_client: VecDeque::with_capacity(64),
        };
        // Every application reads its connection's handshake notices.
        let pairs = this.pairs.clone();
        for p in pairs {
            assert_eq!(this.settle(p), 0);
        }
        this
    }

    /// Moves segments both ways until neither host sends; gives the octets
    /// the server's applications were given.
    /// Each application reads its own end of `p`, as UDP's reads a binding.
    fn settle(&mut self, p: SocketPair) -> usize {
        let theirs = SocketPair {
            local: p.remote,
            remote: p.local,
        };
        let mut delivered = 0;
        loop {
            while let Some(s) = Source::<Output<Buf>>::next(&mut *self.client) {
                self.to_server.extend(wire(s));
            }
            while let Some(s) = Source::<Output<Buf>>::next(&mut *self.server) {
                self.to_client.extend(wire(s));
            }
            while let Some(n) = self.server.read(&theirs) {
                if let Notice::Data(d) = n {
                    delivered += d.len();
                }
            }
            while self.client.read(&p).is_some() {}
            if self.to_server.is_empty() && self.to_client.is_empty() {
                return delivered;
            }
            let now = Time(self.now);
            let _ =
                SM::<IpInput<Buf>>::step(&mut *self.server, now, &mut Feed(&mut self.to_server));
            let _ =
                SM::<IpInput<Buf>>::step(&mut *self.client, now, &mut Feed(&mut self.to_client));
        }
    }

    /// One 64-octet write on the next connection, carried to the end.
    fn segment(&mut self) -> usize {
        let p = self.pairs[self.next];
        self.next = (self.next + 1) % self.pairs.len();
        self.now += 1;
        let call = Call::Write {
            data: Octets::new(self.text.clone()),
            urgent: false,
        };
        let answer = command(&mut self.client, self.now, Command::Call { pair: p, call });
        assert!(matches!(answer, Answer::Called { result: Ok(()), .. }));
        self.settle(p)
    }
}

fn ours<const M: usize, const H: usize>(bencher: Bencher<'_, '_>) {
    let mut pair = Pair::<M, H>::new();
    assert_eq!(pair.segment(), 64);
    Bench::new(bencher)
        .case(format!("fictionet N={M}"))
        .items(1)
        .run(|| {
            let got = pair.segment();
            assert_eq!(got, 64);
            got
        });
}

// ---- segment: smoltcp

struct Smol {
    iface: Interface,
    device: Loopback,
    sockets: SocketSet<'static>,
    clients: Vec<SocketHandle>,
    servers: Vec<SocketHandle>,
    now: i64,
    next: usize,
}

impl Smol {
    fn new(n: usize) -> Self {
        let mut device = Loopback::new(Medium::Ip);
        let config = InterfaceConfig::new(HardwareAddress::Ip);
        let mut iface = Interface::new(config, &mut device, Instant::from_millis(0));
        iface.update_ip_addrs(|addrs| {
            addrs
                .push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 8))
                .expect("address");
        });
        let mut sockets = SocketSet::new(Vec::new());
        let mut servers = Vec::new();
        let mut clients = Vec::new();
        for _ in 0..n {
            let mut s = tcp::Socket::new(
                tcp::SocketBuffer::new(vec![0; 4096]),
                tcp::SocketBuffer::new(vec![0; 4096]),
            );
            s.set_nagle_enabled(false);
            s.set_ack_delay(None);
            s.listen(80).expect("listen");
            servers.push(sockets.add(s));
        }
        for i in 0..n {
            let mut c = tcp::Socket::new(
                tcp::SocketBuffer::new(vec![0; 4096]),
                tcp::SocketBuffer::new(vec![0; 4096]),
            );
            c.set_nagle_enabled(false);
            c.set_ack_delay(None);
            c.connect(
                iface.context(),
                (IpAddress::v4(10, 0, 0, 1), 80),
                10000 + u16::try_from(i).expect("port"),
            )
            .expect("connect");
            clients.push(sockets.add(c));
        }
        let mut this = Self {
            iface,
            device,
            sockets,
            clients,
            servers,
            now: 0,
            next: 0,
        };
        for _ in 0..(4 * n + 16) {
            this.poll();
        }
        for h in &this.clients {
            assert_eq!(
                this.sockets.get::<tcp::Socket<'_>>(*h).state(),
                tcp::State::Established
            );
        }
        // Pair each client with the server socket that took its connection,
        // once, so a write is read from exactly that socket.
        let mut paired = Vec::with_capacity(n);
        for c in &this.clients {
            let local = this
                .sockets
                .get::<tcp::Socket<'_>>(*c)
                .local_endpoint()
                .expect("bound");
            let server = *this
                .servers
                .iter()
                .find(|s| {
                    this.sockets
                        .get::<tcp::Socket<'_>>(**s)
                        .remote_endpoint()
                        .is_some_and(|r| r.port == local.port)
                })
                .expect("a server for each client");
            paired.push(server);
        }
        this.servers = paired;
        this
    }

    fn poll(&mut self) -> bool {
        self.iface.poll(
            Instant::from_millis(self.now),
            &mut self.device,
            &mut self.sockets,
        ) != smoltcp::iface::PollResult::None
    }

    fn segment(&mut self) -> usize {
        let i = self.next;
        self.next = (self.next + 1) % self.clients.len();
        self.now += 1;
        let sent = self
            .sockets
            .get_mut::<tcp::Socket<'_>>(self.clients[i])
            .send_slice(&[7u8; 64])
            .expect("send");
        assert_eq!(sent, 64);
        while self.poll() {}
        let mut delivered = 0;
        let s = self.sockets.get_mut::<tcp::Socket<'_>>(self.servers[i]);
        let mut buf = [0u8; 128];
        while let Ok(n) = s.recv_slice(&mut buf) {
            if n == 0 {
                break;
            }
            assert!(buf[..n].iter().all(|&b| b == 7));
            delivered += n;
        }
        while self.poll() {}
        delivered
    }
}

fn smol(bencher: Bencher<'_, '_>, n: usize) {
    let mut s = Smol::new(n);
    assert_eq!(s.segment(), 64);
    Bench::new(bencher)
        .case(format!("smoltcp N={n}"))
        .items(1)
        .run(|| {
            let got = s.segment();
            assert_eq!(got, 64);
            got
        });
}

#[divan::bench]
fn segment_ours_1(bencher: Bencher<'_, '_>) {
    ours::<1, 2>(bencher);
}

#[divan::bench]
fn segment_ours_64(bencher: Bencher<'_, '_>) {
    ours::<64, 128>(bencher);
}

#[divan::bench]
fn segment_ours_512(bencher: Bencher<'_, '_>) {
    ours::<512, 1024>(bencher);
}

#[divan::bench(args = [1, 64, 512])]
fn segment_smoltcp(bencher: Bencher<'_, '_>, n: usize) {
    smol(bencher, n);
}

/// The binding type is part of the host's interface; keep it named.
const _: Option<Binding> = None;
