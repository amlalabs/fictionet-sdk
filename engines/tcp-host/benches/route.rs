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
use fictionet_core::endpoints::Binding;
use fictionet_core::net::Address;
use fictionet_core::{SM, Source, Stream, Time};
use fictionet_engine_tcp::{Arrival, Command as Call, IpOutput, Notice, Route, Tcp};
use fictionet_engine_tcp_host::index::{Hashed, PairIndex, Scan};
use fictionet_engine_tcp_host::{
    Answer, Command, Config, Connection, Incoming, Ip, IpInput, Keyed, Path, Sent, Settings,
    Socket, SocketPair, TcpHost, Told, World,
};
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

/// Every pair looked up once; the sum of their rows.
fn find_all<X: PairIndex>(index: &X, pairs: &[SocketPair]) -> usize {
    let mut sum = 0;
    for p in pairs {
        sum += index.find(p).unwrap_or(usize::MAX);
    }
    sum
}

fn lookup<X: PairIndex>(bencher: Bencher<'_, '_>, name: &str, rows: usize) {
    let mut index = X::empty(rows, 0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210).expect("fits");
    let pairs: Vec<SocketPair> = (0..rows).map(pair).collect();
    for (row, p) in pairs.iter().enumerate() {
        assert!(index.insert(p, row));
    }
    let expected: usize = (0..rows).sum();
    assert_eq!(find_all(&index, &pairs), expected);
    Bench::new(bencher)
        .case(format!("{name} N={rows}"))
        .items(rows)
        .steady_state()
        .run(|| find_all(black_box(&index), black_box(&pairs)));
}

#[divan::bench(args = ["hashed", "scan"])]
fn lookup_16(bencher: Bencher<'_, '_>, name: &str) {
    if name == "hashed" {
        lookup::<Hashed<32>>(bencher, name, 16);
    } else {
        lookup::<Scan<16>>(bencher, name, 16);
    }
}

#[divan::bench(args = ["hashed", "scan"])]
fn lookup_256(bencher: Bencher<'_, '_>, name: &str) {
    if name == "hashed" {
        lookup::<Hashed<512>>(bencher, name, 256);
    } else {
        lookup::<Scan<256>>(bencher, name, 256);
    }
}

#[divan::bench(args = ["hashed", "scan"])]
fn lookup_4096(bencher: Bencher<'_, '_>, name: &str) {
    if name == "hashed" {
        lookup::<Hashed<8192>>(bencher, name, 4096);
    } else {
        lookup::<Scan<4096>>(bencher, name, 4096);
    }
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
    fn is_local(&self, address: &Address) -> bool {
        address.same(&self.0)
    }
    fn source(&self, _: &Address) -> Option<Address> {
        Some(self.0)
    }
    fn directed_broadcast(&self, _: &Address) -> bool {
        false
    }
    fn path(&self, _: &SocketPair) -> Path {
        Path {
            ipv6: false,
            mms_r: 1480,
            path_mtu: 1500,
        }
    }
}

type Conn = Tcp<Buf, Keyed<Heap>, 4, 16, 65, 4096, 64, 48, 32, 48>;

struct Feed<T>(VecDeque<T>);

impl<T> Source<T> for Feed<T> {
    fn next(&mut self) -> Option<T> {
        self.0.pop_front()
    }
}

struct Pair<const M: usize, const H: usize> {
    client: Box<TcpHost<Net, Buf, Heap, Conn, Hashed<H>, 1, M>>,
    server: Box<TcpHost<Net, Buf, Heap, Conn, Hashed<H>, 1, M>>,
    pairs: Vec<SocketPair>,
    now: u64,
    next: usize,
    text: Buf,
}

fn host<const M: usize, const H: usize>(
    address: Address,
    seed: u8,
) -> Box<TcpHost<Net, Buf, Heap, Conn, Hashed<H>, 1, M>> {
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
        ttl: 64,
    };
    let mut entropy = Stream::new([seed; 32]);
    Box::new(TcpHost::new(config, Net(address), settings, &mut entropy).expect("valid"))
}

fn command<C: Connection<Buf, Settings<Heap>>, const M: usize, const H: usize>(
    h: &mut TcpHost<Net, Buf, Heap, C, Hashed<H>, 1, M>,
    now: u64,
    c: Command<Buf>,
) -> Answer {
    let mut feed = Feed(VecDeque::from([c]));
    let _ = SM::<Command<Buf>>::step(h, Time(now), &mut feed);
    Source::<Answer>::next(h).expect("an answer")
}

fn wire(sent: Sent<Buf>) -> Option<IpInput<Buf>> {
    match sent.output {
        IpOutput::Send(out) => Some(IpInput::Segment(Incoming {
            source: sent.pair.local.address,
            destination: sent.pair.remote.address,
            source_port: sent.pair.local.port,
            destination_port: sent.pair.remote.port,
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
            Command::Listen {
                address: None,
                port: 80,
                backlog: u16::try_from(M).unwrap_or(u16::MAX),
            },
        );
        assert!(matches!(listening, Answer::Listening { result: Ok(_), .. }));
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
        };
        let delivered = this.settle();
        assert_eq!(delivered, 0);
        this
    }

    /// Moves segments both ways until neither host sends; gives the octets
    /// the server's applications were given.
    fn settle(&mut self) -> usize {
        let mut delivered = 0;
        loop {
            let mut to_server = VecDeque::new();
            while let Some(s) = Source::<Sent<Buf>>::next(&mut *self.client) {
                to_server.extend(wire(s));
            }
            let mut to_client = VecDeque::new();
            while let Some(s) = Source::<Sent<Buf>>::next(&mut *self.server) {
                to_client.extend(wire(s));
            }
            while let Some(t) = Source::<Told<Buf>>::next(&mut *self.server) {
                if let Notice::Data(d) = t.notice {
                    delivered += d.len();
                }
            }
            while Source::<Told<Buf>>::next(&mut *self.client).is_some() {}
            if to_server.is_empty() && to_client.is_empty() {
                return delivered;
            }
            let _ =
                SM::<IpInput<Buf>>::step(&mut *self.server, Time(self.now), &mut Feed(to_server));
            let _ =
                SM::<IpInput<Buf>>::step(&mut *self.client, Time(self.now), &mut Feed(to_client));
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
        self.settle()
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
        for h in &self.servers {
            let s = self.sockets.get_mut::<tcp::Socket<'_>>(*h);
            let mut buf = [0u8; 128];
            while let Ok(n) = s.recv_slice(&mut buf) {
                if n == 0 {
                    break;
                }
                delivered += n;
            }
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
