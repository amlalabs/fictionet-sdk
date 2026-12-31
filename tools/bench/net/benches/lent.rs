//! A connection's life in memory that the net has from the start: the work of the
//! row `tcp_lifecycle` of `workloads`, without a heap.
//!
//! It is a program of its own, so that `workloads` holds one copy of the net's
//! code, as a program does.

use std::mem::MaybeUninit;

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::HardwareAddress;
use fictionet_net::socket::tcp::{State, TcpBuffers, TcpOptions};
use fictionet_net::{BorrowedNet, Limits, Net, TcpStream};
use support::SECRETS;

mod pipe;
mod support;

pipe::pipe!(128);

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(65535).send_bytes(65535);
const LIMITS: Limits<'_> = Limits::new().tcp(&[(1, TCP)]);
const OPTIONS: TcpOptions = TcpOptions::new().ack_delay(None);
const SERVER: Endpoint = Endpoint::new(Address::V4([10, 0, 0, 2]), 80);
const DATA: [u8; 256] = [0x5a; 256];

fn main() {
    fictionet_bench_support::main();
}

fn net(device: &mut Pipe, last: u8) -> BorrowedNet<'static> {
    let memory = vec![MaybeUninit::uninit(); LIMITS.memory_bytes()].leak();
    let mut net = Net::builder_in(HardwareAddress::Ip, SECRETS, LIMITS)
        .build_in(memory, device, Instant::from_millis(0))
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, last]), 24).unwrap()])
        .unwrap();
    net
}

/// Two nets and the link between them.
struct World {
    a: BorrowedNet<'static>,
    b: BorrowedNet<'static>,
    da: Pipe,
    db: Pipe,
    /// The two ends of the last connection, over by then.
    last: Option<(TcpStream, TcpStream)>,
    now: i64,
}

impl World {
    fn poll(&mut self) {
        let now = Instant::from_millis(self.now);
        self.a.poll(now, &mut self.da);
        self.b.poll(now, &mut self.db);
    }

    fn poll_until_quiet(&mut self) {
        self.poll();
        while !self.da.rx.borrow().queue.is_empty() || !self.db.rx.borrow().queue.is_empty() {
            self.poll();
        }
    }

    /// The handshake, 256 octets, and a FIN from each end. The next call resets
    /// the client's socket out of TIME-WAIT.
    fn lifecycle(&mut self) {
        self.now += 1;
        if let Some((client, server)) = self.last.take() {
            self.b.abort(server).unwrap();
            self.a.abort(client).unwrap();
        }
        self.poll_until_quiet();

        let port = 10_000 + (self.now % 50_000) as u16;
        let mut listener = self.b.listen(80, 1, TCP, OPTIONS).unwrap();
        let client = self.a.connect(SERVER, port, TCP, OPTIONS).unwrap();
        self.poll_until_quiet();
        let server = self.b.accept(&mut listener).unwrap().expect("accepted");
        // The one socket is the connection's: the listener holds none.
        self.b.close(listener).unwrap();

        assert_eq!(self.a.tcp_mut(&client).send(&DATA).unwrap(), DATA.len());
        self.poll_until_quiet();
        let mut got = [0; DATA.len()];
        assert_eq!(self.b.tcp_mut(&server).recv(&mut got).unwrap(), got.len());
        assert_eq!(got, DATA);

        self.a.tcp_mut(&client).shutdown().unwrap();
        self.poll_until_quiet();
        self.b.tcp_mut(&server).shutdown().unwrap();
        self.poll_until_quiet();
        let state = |net: &BorrowedNet<'_>, end| net.tcp(end).status().unwrap().state;
        assert_eq!(state(&self.b, &server), State::Closed);
        assert_eq!(state(&self.a, &client), State::TimeWait);
        self.last = Some((client, server));
    }
}

#[divan::bench]
fn tcp_lifecycle_lent(bencher: Bencher<'_, '_>) {
    let (mut da, mut db) = pipes(Medium::Ip);
    let mut world = World {
        a: net(&mut da, 1),
        b: net(&mut db, 2),
        da,
        db,
        last: None,
        now: 0,
    };
    Bench::new(bencher)
        .case("tcp_lifecycle_lent fictionet")
        .items(1)
        .steady_state()
        .run(|| world.lifecycle());
}
