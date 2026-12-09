//! The TCP socket's calls go to the set's TCP host:
//! a call made between polls runs at the host's clock, a second connection
//! with the same ends is refused, several listeners on one port each take
//! a handshake, and removing an open socket aborts it.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::{CookieKey, Interface, SocketSet};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::tcp;
use fictionet_net::time::{Duration, Instant};
use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr};

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;
type Log = Rc<RefCell<Vec<(u8, Vec<u8>)>>>;

struct Pipe {
    rx: Shared,
    tx: Shared,
    log: Log,
    who: u8,
}

struct Rx(Vec<u8>);
struct Tx(Shared, Log, u8);

impl RxToken for Rx {
    fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
        f(&self.0)
    }
}

impl TxToken for Tx {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
        let mut p = vec![0; len];
        let r = f(&mut p);
        self.1.borrow_mut().push((self.2, p.clone()));
        self.0.borrow_mut().push_back(p);
        r
    }
}

impl Device for Pipe {
    type RxToken<'a> = Rx;
    type TxToken<'a> = Tx;
    fn receive(&mut self, _: Instant) -> Option<(Rx, Tx)> {
        let p = self.rx.borrow_mut().pop_front()?;
        Some((Rx(p), Tx(self.tx.clone(), self.log.clone(), self.who)))
    }
    fn transmit(&mut self, _: Instant) -> Option<Tx> {
        Some(Tx(self.tx.clone(), self.log.clone(), self.who))
    }
    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = Medium::Ip;
        caps.max_transmission_unit = 1500;
        caps
    }
}

fn iface(device: &mut Pipe, last: u8, cookie_key: Option<CookieKey>) -> Interface {
    let mut config = super::config_of(HardwareAddress::Ip, u64::from(last));
    if let Some(key) = cookie_key {
        config = config.with_cookie_key(key);
    }
    let mut iface = Interface::new(config, device, Instant::from_millis(0));
    iface.update_ip_addrs(|a| {
        a.push(IpCidr::new(IpAddress::v4(10, 0, 0, last), 24))
            .unwrap()
    });
    iface
}

fn sock() -> tcp::Socket<'static> {
    let mut s = tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 65535]),
        tcp::SocketBuffer::new(vec![0; 65535]),
    );
    s.set_ack_delay(None);
    s
}

struct World {
    a: Interface,
    b: Interface,
    da: Pipe,
    db: Pipe,
    sa: SocketSet<'static>,
    sb: SocketSet<'static>,
    log: Log,
}

impl World {
    fn new() -> Self {
        Self::with_server_cookie_key(None)
    }

    fn with_server_cookie_key(key: Option<CookieKey>) -> Self {
        let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let log = Rc::new(RefCell::new(Vec::new()));
        let mut da = Pipe {
            rx: x.clone(),
            tx: y.clone(),
            log: log.clone(),
            who: 1,
        };
        let mut db = Pipe {
            rx: y,
            tx: x,
            log: log.clone(),
            who: 2,
        };
        let a = iface(&mut da, 1, None);
        let b = iface(&mut db, 2, key);
        World {
            a,
            b,
            da,
            db,
            sa: SocketSet::new(vec![]),
            sb: SocketSet::new(vec![]),
            log,
        }
    }

    /// Polls both ends at `ms` until the link is quiet.
    fn settle(&mut self, ms: i64) {
        let now = Instant::from_millis(ms);
        for _ in 0..100 {
            self.a.poll(now, &mut self.da, &mut self.sa);
            self.b.poll(now, &mut self.db, &mut self.sb);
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
    let mut s = sock();
    s.listen(80).unwrap();
    let _server = w.sb.add(s);
    let mut c = sock();
    c.connect(w.a.context(), (IpAddress::v4(10, 0, 0, 2), 80), 10000)
        .unwrap();
    let client = w.sa.add(c);
    for t in 0..4 {
        w.settle(t);
    }
    assert!(w.sa.get::<tcp::Socket<'_>>(client).may_send());
    for t in [1_000, 10_000, 30_000, 60_000] {
        w.settle(t);
    }
    let before = w.log.borrow().len();
    w.sa.get_mut::<tcp::Socket<'_>>(client)
        .set_keep_alive(Some(Duration::from_millis(5_000)));
    let wake = w.a.poll_at(Instant::from_millis(60_000), &w.sa);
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
    w.settle(65_000);
    assert_eq!(
        w.segments(1, before).len(),
        1,
        "the keep-alive goes at 65,000"
    );
}

/// A second connection with the ends of one that exists is
/// refused (RFC 9293 section 3.10.1: "error: connection already exists").
#[test]
fn a_second_connect_with_the_same_ends_is_refused() {
    let mut w = World::new();
    w.settle(0);
    let mut c1 = sock();
    c1.connect(w.a.context(), (IpAddress::v4(10, 0, 0, 2), 80), 10000)
        .unwrap();
    let _h1 = w.sa.add(c1);
    let h2 = w.sa.add(sock());
    let second = w.sa.get_mut::<tcp::Socket<'_>>(h2).connect(
        w.a.context(),
        (IpAddress::v4(10, 0, 0, 2), 80),
        10000,
    );
    assert_eq!(second, Err(tcp::ConnectError::InvalidState));
    assert_eq!(w.sa.get::<tcp::Socket<'_>>(h2).state(), tcp::State::Closed);
    w.settle(1);
    let syns: Vec<_> = w
        .segments(1, 0)
        .into_iter()
        .filter(|&(_, _, f)| f & SYN != 0)
        .collect();
    assert_eq!(syns, vec![(10000, 80, SYN)], "one SYN for the pair");
}

/// Two listeners on one port each take a handshake that
/// arrives between two of the server's polls.
#[test]
fn two_listeners_on_one_port_each_take_a_handshake() {
    let mut w = World::new();
    let mut l1 = sock();
    l1.listen(80).unwrap();
    let s1 = w.sb.add(l1);
    let mut l2 = sock();
    l2.listen(80).unwrap();
    let s2 = w.sb.add(l2);
    let mut c1 = sock();
    c1.connect(w.a.context(), (IpAddress::v4(10, 0, 0, 2), 80), 10000)
        .unwrap();
    let c1 = w.sa.add(c1);
    let mut c2 = sock();
    c2.connect(w.a.context(), (IpAddress::v4(10, 0, 0, 2), 80), 10001)
        .unwrap();
    let c2 = w.sa.add(c2);
    for t in 0..4 {
        w.settle(t);
    }
    for h in [s1, s2] {
        assert_eq!(
            w.sb.get::<tcp::Socket<'_>>(h).state(),
            tcp::State::Established
        );
    }
    for h in [c1, c2] {
        assert_eq!(
            w.sa.get::<tcp::Socket<'_>>(h).state(),
            tcp::State::Established
        );
    }
    assert!(
        w.segments(2, 0).iter().all(|&(_, _, f)| f & RST == 0),
        "no SYN is reset"
    );
}

#[test]
fn configured_syn_cookie_admits_the_next_live_listener() {
    let mut w = World::with_server_cookie_key(Some(CookieKey::new([19; 32])));
    let mut first = sock();
    first.listen(80).unwrap();
    let first = w.sb.add(first);
    let mut client = sock();
    client
        .connect(w.a.context(), (IpAddress::v4(10, 0, 0, 2), 80), 10000)
        .unwrap();
    let client = w.sa.add(client);
    w.settle(0);
    assert_eq!(
        w.sb.get::<tcp::Socket<'_>>(first).state(),
        tcp::State::Established
    );
    assert_eq!(
        w.sa.get::<tcp::Socket<'_>>(client).state(),
        tcp::State::Established
    );

    let mut next = sock();
    next.connect(w.a.context(), (IpAddress::v4(10, 0, 0, 2), 80), 10001)
        .unwrap();
    let next = w.sa.add(next);
    let before = w.log.borrow().len();
    let now = Instant::from_millis(1);
    w.a.poll(now, &mut w.da, &mut w.sa);
    w.b.poll(now, &mut w.db, &mut w.sb);
    assert_eq!(w.segments(2, before), [(80, 10001, SYN | ACK)]);

    let mut listener = sock();
    listener.listen(80).unwrap();
    let listener = w.sb.add(listener);
    w.settle(2);
    assert_eq!(
        w.sb.get::<tcp::Socket<'_>>(first).state(),
        tcp::State::Established
    );
    assert_eq!(
        w.sb.get::<tcp::Socket<'_>>(listener).state(),
        tcp::State::Established
    );
    assert_eq!(
        w.sa.get::<tcp::Socket<'_>>(next).state(),
        tcp::State::Established
    );
}

/// Removing an open socket from its set is ABORT,
/// so the peer gets the reset (RFC 9293 section 3.10.5).
#[test]
fn removing_an_open_socket_sends_a_reset() {
    let mut w = World::new();
    let mut s = sock();
    s.listen(80).unwrap();
    let server = w.sb.add(s);
    let mut c = sock();
    c.connect(w.a.context(), (IpAddress::v4(10, 0, 0, 2), 80), 10000)
        .unwrap();
    let client = w.sa.add(c);
    for t in 0..4 {
        w.settle(t);
    }
    assert_eq!(
        w.sb.get::<tcp::Socket<'_>>(server).state(),
        tcp::State::Established
    );
    let before = w.log.borrow().len();
    let removed = w.sa.remove(client);
    assert!(matches!(removed, fictionet_net::socket::Socket::Tcp(_)));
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
        w.sb.get::<tcp::Socket<'_>>(server).state(),
        tcp::State::Closed,
        "the peer took the reset"
    );
}
