//! On a heap, the table of a connection's sent packets starts small and takes
//! more memory when the connection has more packets on their way.

use std::collections::VecDeque;
use std::mem::MaybeUninit;
use std::net::Ipv4Addr;

use fictionet_core::Cidr;
use fictionet_net::address::HardwareAddress;
use fictionet_net::phy::{Device, DeviceCapabilities, Loopback, Medium};
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Limits, Net, OwnedNet, TcpStream};

use super::allocator::{Ledger, builder};
use super::secrets_of;

const ADDRESS: Ipv4Addr = Ipv4Addr::new(10, 0, 0, 1);

/// The octets of a default socket's two buffers, and of the runs of early text
/// and of the scoreboard, 16 each.
const BUFFERS: usize = 2 * 65_536;
const RUN_TABLES: usize = 16 * (256 + 65_536 / 1072 + 1);

/// What the table of sent packets may take at the open: a sixteenth of an octet
/// for each octet of the send buffer, and some places.
const SMALL: usize = 65_536 / 16 + 512;

fn network<'l>(ledger: &'l Ledger, device: &mut Loopback) -> OwnedNet<&'l Ledger> {
    let mut net = builder()
        .allocator(ledger)
        .build(device, Instant::ZERO)
        .expect("a network");
    net.set_ip_addrs(&[Cidr::new(ADDRESS.into(), 24).expect("a prefix")])
        .expect("an address");
    net
}

/// A connection and its other end, made at 0 ms.
fn connected(net: &mut OwnedNet<&Ledger>, device: &mut Loopback) -> (TcpStream, TcpStream) {
    let options = TcpOptions::new().nagle(false);
    let mut listener = net
        .listen(80, 1, TcpBuffers::new(), options)
        .expect("a listener");
    let client = net
        .connect((ADDRESS, 80), 5000, TcpBuffers::new(), options)
        .expect("a connection");
    for _ in 0..8 {
        net.poll(Instant::ZERO, device);
    }
    let server = net.accept(&mut listener).expect("no refusal");
    net.close(listener).expect("it was open");
    (client, server.expect("a client"))
}

#[test]
fn an_open_socket_has_a_small_table() {
    let ledger = Ledger::new(usize::MAX);
    let mut device = Loopback::new(Medium::Ip);
    let mut net = network(&ledger, &mut device);
    let empty = ledger.octets();
    let _client = net
        .connect((ADDRESS, 80), 5000, TcpBuffers::new(), TcpOptions::new())
        .expect("a connection");
    let table = ledger.octets() - empty - BUFFERS - RUN_TABLES;
    assert!(table <= SMALL, "{table} octets");
}

#[test]
fn a_bulk_transfer_leaves_a_small_table() {
    let ledger = Ledger::new(usize::MAX);
    let mut device = Loopback::new(Medium::Ip);
    let mut net = network(&ledger, &mut device);
    let empty = ledger.octets();
    let (client, server) = connected(&mut net, &mut device);
    let (mut sent, mut read) = (0, 0);
    let mut octets = [0; 8192];
    for ms in 0..1000 {
        while let Ok(taken @ 1..) = net.tcp_mut(&client).send(&[7; 8192]) {
            sent += taken;
        }
        net.poll(Instant::from_millis(ms), &mut device);
        while let Ok(taken @ 1..) = net.tcp_mut(&server).recv(&mut octets) {
            read += taken;
        }
    }
    assert!(read > 4_000_000, "{read} of {sent} octets");
    let tables = ledger.octets() - empty - 2 * (BUFFERS + RUN_TABLES);
    assert!(tables <= 2 * SMALL, "{tables} octets");
}

/// One end of a link that takes every frame and hands over what is put in.
#[derive(Default)]
struct End {
    arrived: VecDeque<Vec<u8>>,
    lent: Vec<u8>,
    sent: Vec<Vec<u8>>,
}

impl Device for End {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.lent = self.arrived.pop_front()?;
        Some(&self.lent)
    }

    fn release(&mut self) {}

    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.lent = vec![0; len];
        Some(&mut self.lent)
    }

    fn send(&mut self) {
        self.sent.push(std::mem::take(&mut self.lent));
    }

    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            ..DeviceCapabilities::default()
        }
    }
}

/// How the client writes, and what the link does with it.
#[derive(Clone, Copy)]
struct Traffic {
    seed: u64,
    /// The most octets of one write, and how many writes there are in a
    /// millisecond at most.
    write: u64,
    writes: u64,
    /// One frame in so many is lost; none for 0.
    loss: u64,
    /// Milliseconds a frame is on its way.
    delay: i64,
    /// The client writes for so long. The run ends when the server has read all.
    ms: i64,
}

/// What a run looks like from outside: every frame with its time, when each
/// network wants its next poll, what the client wrote and what the server read.
#[derive(Default, PartialEq)]
struct Seen {
    frames: Vec<(i64, usize, Vec<u8>)>,
    polls: Vec<[Option<Instant>; 2]>,
    written: Vec<u8>,
    read: Vec<u8>,
}

/// Sends the client's writes over a link to the server and polls both networks
/// every millisecond. `$each` runs after each one.
macro_rules! run {
    ($nets:expr, $traffic:expr, $opened:block, $each:block) => {{
        let (mut nets, traffic): (_, Traffic) = ($nets, $traffic);
        let mut state = traffic.seed;
        let mut next = move |bound: u64| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state % bound
        };
        let mut ends = [End::default(), End::default()];
        let mut seen = Seen::default();
        let mut way = VecDeque::new();
        let options = TcpOptions::new().nagle(false);
        for (net, last) in nets.iter_mut().zip([1, 2]) {
            let address = Ipv4Addr::new(10, 0, 0, last);
            net.set_ip_addrs(&[Cidr::new(address.into(), 24).expect("a prefix")])
                .expect("an address");
        }
        let mut listener = nets[1]
            .listen(80, 1, TcpBuffers::new(), options)
            .expect("a listener");
        let client = nets[0]
            .connect(
                (Ipv4Addr::new(10, 0, 0, 2), 80),
                5000,
                TcpBuffers::new(),
                options,
            )
            .expect("a connection");
        $opened
        let mut server = None;
        let mut octet = 0u8;
        let mut ms = 0;
        while ms < traffic.ms || seen.read.len() < seen.written.len() {
            assert!(ms < 1_000_000, "every octet arrives");
            let now = Instant::from_millis(ms);
            while let Some((_, to, frame)) = way.pop_front_if(|(at, _, _)| *at <= ms) {
                let end: &mut End = &mut ends[to];
                end.arrived.push_back(frame);
            }
            if server.is_some() && ms < traffic.ms {
                for _ in 0..next(traffic.writes + 1) {
                    let len = 1 + next(traffic.write) as usize;
                    octet = octet.wrapping_add(1);
                    if let Ok(taken) = nets[0].tcp_mut(&client).send(&vec![octet; len]) {
                        seen.written.extend(std::iter::repeat_n(octet, taken));
                    }
                    nets[0].poll(now, &mut ends[0]);
                }
            }
            for (at, net) in nets.iter_mut().enumerate() {
                net.poll(now, &mut ends[at]);
                for frame in ends[at].sent.drain(..) {
                    seen.frames.push((ms, at, frame.clone()));
                    if traffic.loss == 0 || server.is_none() || next(traffic.loss) != 0 {
                        way.push_back((ms + traffic.delay, 1 - at, frame));
                    }
                }
            }
            if server.is_none() {
                server = nets[1].accept(&mut listener).expect("no refusal");
            }
            if let Some(server) = &server {
                let mut octets = [0; 4096];
                while let Ok(read @ 1..) = nets[1].tcp_mut(server).recv(&mut octets) {
                    seen.read.extend_from_slice(&octets[..read]);
                }
            }
            seen.polls.push([0, 1].map(|at| nets[at].poll_at(now)));
            $each
            ms += 1;
        }
        assert!(nets[0].tcp(&client).status().expect("open").may_send);
        assert!(seen.read == seen.written, "the octets written, in order");
        (seen, nets, client, ms)
    }};
}

/// The run on two networks whose tables have their full size from the start.
fn in_arrays(traffic: Traffic) -> Seen {
    let groups = [(1, TcpBuffers::new())];
    let limits = Limits::new().tcp(&groups);
    let mut memory = [0, 1].map(|_| vec![MaybeUninit::uninit(); limits.memory_bytes()]);
    let nets = memory.each_mut().map(|memory| {
        Net::builder_in(HardwareAddress::Ip, secrets_of(1, 1), limits)
            .build_in(memory, &mut End::default(), Instant::ZERO)
            .expect("a network")
    });
    run!(nets, traffic, {}, {}).0
}

/// What the memory of the client did in a run on a heap.
struct Memory {
    /// The most octets it had more than when its socket had just opened.
    most: usize,
    /// How often it asked for more.
    asked: usize,
}

/// The run on two networks on a heap. `opened` sets the client's allocator up
/// once the sockets are open.
fn on_heaps(traffic: Traffic, opened: impl Fn(&Ledger)) -> (Seen, Memory) {
    let ledgers = [Ledger::new(usize::MAX), Ledger::new(usize::MAX)];
    let nets = ledgers.each_ref().map(|ledger| {
        Net::builder(HardwareAddress::Ip, secrets_of(1, 1))
            .tcp_capacity(1)
            .udp_capacity(1)
            .allocator(ledger)
            .build(&mut End::default(), Instant::ZERO)
            .expect("a network")
    });
    let ledger = &ledgers[0];
    let empty = ledger.octets();
    let (first, asked);
    let mut most = 0;
    let (seen, mut nets, client, ended) = run!(
        nets,
        traffic,
        {
            first = ledger.octets();
            asked = ledger.asked();
            opened(ledger);
        },
        { most = most.max(ledger.octets() - first) }
    );
    let asked = ledger.asked() - asked;
    nets[0].abort(client).expect("it was open");
    nets[0].poll(Instant::from_millis(ended), &mut End::default());
    assert_eq!(ledger.octets(), empty, "a grown table goes back too");
    (seen, Memory { most, asked })
}

const BULK: Traffic = Traffic {
    seed: 1,
    write: 4000,
    writes: 6,
    loss: 0,
    delay: 10,
    ms: 1500,
};
const LOSSY: Traffic = Traffic { loss: 40, ..BULK };
const SMALL_WRITES: Traffic = Traffic {
    write: 40,
    writes: 8,
    delay: 40,
    ..BULK
};
const LOSSY_WRITES: Traffic = Traffic {
    loss: 60,
    ..SMALL_WRITES
};

/// Thousands of packets of one or two octets on their way.
const TINY_WRITES: Traffic = Traffic {
    write: 2,
    writes: 40,
    delay: 100,
    ms: 4000,
    ..BULK
};

#[test]
fn a_table_that_grows_sends_what_the_largest_one_does() {
    for traffic in [BULK, LOSSY, SMALL_WRITES, LOSSY_WRITES, TINY_WRITES] {
        for seed in 1..=4 {
            let traffic = Traffic { seed, ..traffic };
            let (seen, _) = on_heaps(traffic, |_| ());
            assert!(seen == in_arrays(traffic));
        }
    }
}

#[test]
fn a_bulk_transfer_with_and_without_loss_never_asks_for_more() {
    for traffic in [BULK, LOSSY] {
        assert_eq!(on_heaps(traffic, |_| ()).1.asked, 0);
    }
}

#[test]
fn a_table_grows_to_its_full_size_and_no_further() {
    let (_, memory) = on_heaps(TINY_WRITES, |_| ());
    assert!(memory.asked <= 5, "{} requests", memory.asked);
    assert!(memory.most <= 123_424, "{} octets", memory.most);
}

#[test]
fn a_refused_request_is_made_again_and_nothing_is_lost() {
    let whole = in_arrays(TINY_WRITES);
    let requests = on_heaps(TINY_WRITES, |_| ()).1.asked;
    for granted in 0..requests {
        let (seen, memory) = on_heaps(TINY_WRITES, |ledger| ledger.refuse_one_after(granted));
        assert_eq!(memory.asked, requests + 1, "{granted}");
        assert!(seen == whole, "{granted}");
    }
}

#[test]
fn a_connection_whose_table_never_grows_delivers_every_octet() {
    let lossy = Traffic {
        seed: 2,
        ..LOSSY_WRITES
    };
    for traffic in [SMALL_WRITES, lossy, TINY_WRITES] {
        for granted in 0..2 {
            let (_, memory) = on_heaps(traffic, |ledger| ledger.grant(granted));
            assert!(memory.asked > granted, "{granted}");
        }
    }
}
