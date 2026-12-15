//! The TCP socket's calls go to the set's TCP host:
//! a call made between polls runs at the host's clock, a second connection
//! with the same ends is refused, several listeners on one port each take
//! a handshake, and removing an open socket aborts it.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::{CookieKey, Interface, OwnedSocketSet, SocketConfig, TcpHandle};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp;
use fictionet_net::time::{Duration, Instant};
use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint};

use super::memory::{owned, tcp_only, tcp_options};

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

fn iface(device: &mut Pipe, last: u8, cookie_key: Option<CookieKey>) -> Interface {
    let mut config = super::config_of(HardwareAddress::Ip, u64::from(last));
    if let Some(key) = cookie_key {
        config = config.with_cookie_key(key);
    }
    let mut iface = Interface::new(config, device, Instant::from_millis(0)).unwrap();
    iface
        .update_ip_addrs(|a| {
            a.push(IpCidr::new(IpAddress::v4(10, 0, 0, last), 24).unwrap())
                .unwrap()
        })
        .unwrap();
    iface
}

/// The limits of each end: TCP buffers of 65535 octets each way.
const fn limits(id: u32) -> SocketConfig {
    tcp_only(id, 4, 65535)
}

/// A socket of `set` with immediate ACKs.
fn sock(set: &mut OwnedSocketSet) -> TcpHandle {
    let h = set.add_tcp().unwrap();
    tcp_options(set.tcp_mut(), h, |o| o.ack_delay = None);
    h
}

/// A socket of `set` listening on `port`.
fn listener(set: &mut OwnedSocketSet, port: u16) -> TcpHandle {
    let h = sock(set);
    set.tcp_mut().listen(h, port.into()).unwrap();
    h
}

/// The remote end every client connects to.
fn server_end() -> IpEndpoint {
    IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 80)
}

struct World {
    a: Interface,
    b: Interface,
    da: Pipe,
    db: Pipe,
    sa: OwnedSocketSet,
    sb: OwnedSocketSet,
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
        let a = iface(&mut da, 1, None);
        let b = iface(&mut db, 2, key);
        let (sa, sb) = (owned(&limits(1), &a), owned(&limits(2), &b));
        Self {
            a,
            b,
            da,
            db,
            sa,
            sb,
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
    let _server = listener(&mut w.sb, 80);
    let client = sock(&mut w.sa);
    w.sa.tcp_mut()
        .connect(client, w.a.context(), server_end().into(), 10000.into())
        .unwrap();
    for t in 0..4 {
        w.settle(t);
    }
    assert!(w.sa.tcp().status(client).unwrap().may_send);
    for t in [1_000, 10_000, 30_000, 60_000] {
        w.settle(t);
    }
    let before = w.log.borrow().len();
    tcp_options(w.sa.tcp_mut(), client, |o| {
        o.keep_alive = Some(Duration::from_millis(5_000));
    });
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
    let h1 = sock(&mut w.sa);
    w.sa.tcp_mut()
        .connect(h1, w.a.context(), server_end().into(), 10000.into())
        .unwrap();
    let h2 = sock(&mut w.sa);
    let second =
        w.sa.tcp_mut()
            .connect(h2, w.a.context(), server_end().into(), 10000.into());
    assert_eq!(second, Err(tcp::ConnectError::InvalidState));
    assert_eq!(w.sa.tcp().status(h2).unwrap().state, tcp::State::Closed);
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
    let s1 = listener(&mut w.sb, 80);
    let s2 = listener(&mut w.sb, 80);
    let c1 = sock(&mut w.sa);
    w.sa.tcp_mut()
        .connect(c1, w.a.context(), server_end().into(), 10000.into())
        .unwrap();
    let c2 = sock(&mut w.sa);
    w.sa.tcp_mut()
        .connect(c2, w.a.context(), server_end().into(), 10001.into())
        .unwrap();
    for t in 0..4 {
        w.settle(t);
    }
    for h in [s1, s2] {
        assert_eq!(w.sb.tcp().status(h).unwrap().state, tcp::State::Established);
    }
    for h in [c1, c2] {
        assert_eq!(w.sa.tcp().status(h).unwrap().state, tcp::State::Established);
    }
    assert!(
        w.segments(2, 0).iter().all(|&(_, _, f)| f & RST == 0),
        "no SYN is reset"
    );
}

#[test]
fn configured_syn_cookie_admits_the_next_live_listener() {
    let mut w = World::with_server_cookie_key(Some(CookieKey::new([19; 32])));
    let first = listener(&mut w.sb, 80);
    let client = sock(&mut w.sa);
    w.sa.tcp_mut()
        .connect(client, w.a.context(), server_end().into(), 10000.into())
        .unwrap();
    w.settle(0);
    assert_eq!(
        w.sb.tcp().status(first).unwrap().state,
        tcp::State::Established
    );
    assert_eq!(
        w.sa.tcp().status(client).unwrap().state,
        tcp::State::Established
    );

    let next = sock(&mut w.sa);
    w.sa.tcp_mut()
        .connect(next, w.a.context(), server_end().into(), 10001.into())
        .unwrap();
    let before = w.log.borrow().len();
    let now = Instant::from_millis(1);
    w.a.poll(now, &mut w.da, &mut w.sa);
    w.b.poll(now, &mut w.db, &mut w.sb);
    assert_eq!(w.segments(2, before), [(80, 10001, SYN | ACK)]);

    let listener = listener(&mut w.sb, 80);
    w.settle(2);
    assert_eq!(
        w.sb.tcp().status(first).unwrap().state,
        tcp::State::Established
    );
    assert_eq!(
        w.sb.tcp().status(listener).unwrap().state,
        tcp::State::Established
    );
    assert_eq!(
        w.sa.tcp().status(next).unwrap().state,
        tcp::State::Established
    );
}

/// Removing an open socket from its set is ABORT,
/// so the peer gets the reset (RFC 9293 section 3.10.5).
#[test]
fn removing_an_open_socket_sends_a_reset() {
    let mut w = World::new();
    let server = listener(&mut w.sb, 80);
    let client = sock(&mut w.sa);
    w.sa.tcp_mut()
        .connect(client, w.a.context(), server_end().into(), 10000.into())
        .unwrap();
    for t in 0..4 {
        w.settle(t);
    }
    assert_eq!(
        w.sb.tcp().status(server).unwrap().state,
        tcp::State::Established
    );
    let before = w.log.borrow().len();
    w.sa.remove_tcp(client).unwrap();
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
        w.sb.tcp().status(server).unwrap().state,
        tcp::State::Closed,
        "the peer took the reset"
    );
}
