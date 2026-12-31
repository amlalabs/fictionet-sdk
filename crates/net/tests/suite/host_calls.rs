//! The TCP socket's calls go to the set's TCP host:
//! a call made between polls runs at the host's clock, a second connection
//! with the same ends is refused, several listeners on one port each take
//! a handshake, and removing an open socket aborts it.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use super::allocator::{FullNet, build_full};
use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::HardwareAddress;
use fictionet_net::error::ConnectError;
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::time::{Duration, Instant};
use fictionet_net::{Net, TcpListener, TcpStream};

const TCP: TcpBuffers = super::memory::tcp_of(65535);

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;
type Log = Rc<RefCell<Vec<(u8, Vec<u8>)>>>;

struct Pipe {
    rx: Shared,
    tx: Shared,
    log: Log,
    who: u8,
    frame: Vec<u8>,
}

impl Device for Pipe {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.frame = self.rx.borrow_mut().pop_front()?;
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        let p = core::mem::take(&mut self.frame);
        self.log.borrow_mut().push((self.who, p.clone()));
        self.tx.borrow_mut().push_back(p);
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            ..DeviceCapabilities::default()
        }
    }
}

/// The network at 10.0.0.`last`, of four TCP sockets, its UDP ports drawn from `[last; 32]`.
fn net(device: &mut Pipe, last: u8, cookie_key: Option<[u8; 32]>) -> FullNet {
    let secrets = super::secrets_of(u64::from(last), last);
    let mut builder = Net::builder(HardwareAddress::Ip, secrets).tcp_capacity(4);
    if let Some(key) = cookie_key {
        builder = builder.syn_cookies(key);
    }
    let mut net = build_full(builder, device);
    net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, last]), 24).unwrap()])
        .unwrap();
    net
}

/// A listener of `net` on `port` with immediate ACKs.
fn listener(net: &mut FullNet, port: u16) -> TcpListener {
    net.listen(port, 1, TCP, TcpOptions::new().ack_delay(None))
        .unwrap()
}

/// A connection of `net` to the server from `port`, with immediate ACKs.
fn connect(net: &mut FullNet, port: u16) -> Result<TcpStream, ConnectError> {
    net.connect(server_end(), port, TCP, TcpOptions::new().ack_delay(None))
}

/// The connection `listener` took once its handshake is done.
fn accept(net: &mut FullNet, listener: &mut TcpListener) -> TcpStream {
    net.accept(listener)
        .unwrap()
        .expect("the listener took a connection")
}

/// The state of `stream`.
fn state(net: &mut FullNet, stream: &TcpStream) -> tcp::State {
    net.tcp(stream).status().unwrap().state
}

/// The remote end every client connects to.
fn server_end() -> Endpoint {
    Endpoint::new(Address::V4([10, 0, 0, 2]), 80)
}

struct World {
    a: FullNet,
    b: FullNet,
    da: Pipe,
    db: Pipe,
    log: Log,
}

impl World {
    fn new() -> Self {
        Self::with_server_cookie_key(None)
    }

    fn with_server_cookie_key(key: Option<[u8; 32]>) -> Self {
        let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let log = Rc::new(RefCell::new(Vec::new()));
        let mut da = Pipe {
            frame: Vec::new(),
            rx: x.clone(),
            tx: y.clone(),
            log: log.clone(),
            who: 1,
        };
        let mut db = Pipe {
            frame: Vec::new(),
            rx: y,
            tx: x,
            log: log.clone(),
            who: 2,
        };
        let a = net(&mut da, 1, None);
        let b = net(&mut db, 2, key);
        Self { a, b, da, db, log }
    }

    /// Polls both ends at `ms` until the link is quiet.
    fn settle(&mut self, ms: i64) {
        let now = Instant::from_millis(ms);
        for _ in 0..100 {
            self.a.poll(now, &mut self.da);
            self.b.poll(now, &mut self.db);
            if self.da.rx.borrow().is_empty() && self.db.rx.borrow().is_empty() {
                return;
            }
        }
        panic!("never quiet");
    }

    /// The frames `who` sent from `from` on, as (source port, destination
    /// port, TCP flags) of IPv4 packets with no options.
    fn segments(&self, who: u8, from: usize) -> Vec<(u16, u16, u8)> {
        self.log.borrow()[from..]
            .iter()
            .filter(|(w, p)| *w == who && p.len() >= 40 && p[9] == 6)
            .map(|(_, p)| {
                (
                    u16::from_be_bytes([p[20], p[21]]),
                    u16::from_be_bytes([p[22], p[23]]),
                    p[33],
                )
            })
            .collect()
    }
}

const SYN: u8 = 0x02;
const RST: u8 = 0x04;
const ACK: u8 = 0x10;

/// A keep-alive turned on after a quiet minute counts its
/// interval from the host's clock, so the first keep-alive goes five
/// seconds after the call, not at the next poll.
#[test]
fn keep_alive_set_after_a_quiet_minute_counts_from_the_host_clock() {
    let mut w = World::new();
    let _server = listener(&mut w.b, 80);
    let client = connect(&mut w.a, 10000).unwrap();
    for t in 0..4 {
        w.settle(t);
    }
    assert!(w.a.tcp(&client).status().unwrap().may_send);
    for t in [1_000, 10_000, 30_000, 60_000] {
        w.settle(t);
    }
    let before = w.log.borrow().len();
    let mut c = w.a.tcp_mut(&client);
    let options = c
        .options()
        .unwrap()
        .keep_alive(Some(Duration::from_millis(5_000)));
    c.set_options(options).unwrap();
    let wake = w.a.poll_at(Instant::from_millis(60_000));
    assert!(
        wake.is_some_and(|t| t >= Instant::from_millis(65_000)),
        "the keep-alive is due five seconds after the call: {wake:?}"
    );
    w.settle(60_001);
    assert_eq!(
        w.segments(1, before),
        vec![],
        "nothing goes one millisecond after the call"
    );
    w.settle(65_001);
    assert_eq!(
        w.segments(1, before).len(),
        1,
        "the keep-alive goes at 65,001"
    );
}

/// A second connection with the ends of one that exists is
/// refused (RFC 9293 section 3.10.1: "error: connection already exists"),
/// and the refused open leaves its row free.
#[test]
fn a_second_connect_with_the_same_ends_is_refused() {
    let mut w = World::new();
    w.settle(0);
    let _first = connect(&mut w.a, 10000).unwrap();
    let second = connect(&mut w.a, 10000);
    assert_eq!(second, Err(ConnectError::InvalidState));
    w.settle(1);
    let syns: Vec<_> = w
        .segments(1, 0)
        .into_iter()
        .filter(|&(_, _, f)| f & SYN != 0)
        .collect();
    assert_eq!(syns, vec![(10000, 80, SYN)], "one SYN for the pair");
    // The refused open holds no row: the three rows left each take a
    // connection, and a fourth finds none.
    let elsewhere = Endpoint::new(Address::V4([10, 0, 0, 3]), 80);
    for port in 10001..10004 {
        let _other =
            w.a.connect(elsewhere, port, TCP, TcpOptions::new())
                .unwrap();
    }
    assert_eq!(
        w.a.connect(elsewhere, 10004, TCP, TcpOptions::new()),
        Err(ConnectError::Full)
    );
}

/// Two listeners on one port each take a handshake that
/// arrives between two of the server's polls.
#[test]
fn two_listeners_on_one_port_each_take_a_handshake() {
    let mut w = World::new();
    let mut s1 = listener(&mut w.b, 80);
    let mut s2 = listener(&mut w.b, 80);
    let c1 = connect(&mut w.a, 10000).unwrap();
    let c2 = connect(&mut w.a, 10001).unwrap();
    for t in 0..4 {
        w.settle(t);
    }
    for l in [&mut s1, &mut s2] {
        let h = accept(&mut w.b, l);
        assert_eq!(state(&mut w.b, &h), tcp::State::Established);
    }
    for h in [&c1, &c2] {
        assert_eq!(state(&mut w.a, h), tcp::State::Established);
    }
    assert!(
        w.segments(2, 0).iter().all(|&(_, _, f)| f & RST == 0),
        "no SYN is reset"
    );
}

#[test]
fn configured_syn_cookie_admits_the_next_live_listener() {
    let mut w = World::with_server_cookie_key(Some([19; 32]));
    let mut first_listener = listener(&mut w.b, 80);
    let client = connect(&mut w.a, 10000).unwrap();
    w.settle(0);
    // The port's only listener took the connection and listens no more.
    let first = accept(&mut w.b, &mut first_listener);
    w.b.close(first_listener).unwrap();
    assert_eq!(state(&mut w.b, &first), tcp::State::Established);
    assert_eq!(state(&mut w.a, &client), tcp::State::Established);

    let next = connect(&mut w.a, 10001).unwrap();
    let before = w.log.borrow().len();
    let now = Instant::from_millis(1);
    w.a.poll(now, &mut w.da);
    w.b.poll(now, &mut w.db);
    assert_eq!(w.segments(2, before), [(80, 10001, SYN | ACK)]);

    let mut listener = listener(&mut w.b, 80);
    w.settle(2);
    assert_eq!(state(&mut w.b, &first), tcp::State::Established);
    let taken = accept(&mut w.b, &mut listener);
    assert_eq!(state(&mut w.b, &taken), tcp::State::Established);
    assert_eq!(state(&mut w.a, &next), tcp::State::Established);
}

/// Aborting an open connection (smoltcp's removal of its socket from the
/// set) sends the peer the reset (RFC 9293 section 3.10.5).
#[test]
fn removing_an_open_socket_sends_a_reset() {
    let mut w = World::new();
    let mut l = listener(&mut w.b, 80);
    let client = connect(&mut w.a, 10000).unwrap();
    for t in 0..4 {
        w.settle(t);
    }
    let server = accept(&mut w.b, &mut l);
    assert_eq!(state(&mut w.b, &server), tcp::State::Established);
    let before = w.log.borrow().len();
    w.a.abort(client).unwrap();
    w.settle(5);
    let resets: Vec<_> = w
        .segments(1, before)
        .into_iter()
        .filter(|&(_, _, f)| f & RST != 0)
        .collect();
    assert_eq!(resets.len(), 1, "one reset from the removed socket");
    assert_eq!(resets[0].0, 10000);
    assert_eq!(resets[0].2 & !ACK, RST);
    assert_eq!(
        state(&mut w.b, &server),
        tcp::State::Closed,
        "the peer took the reset"
    );
}
