//! Programs written against smoltcp 0.14's socket API, ported to `Net`
//! call for call (net/docs/porting.md), run on two networks joined by an
//! in-memory IP link: each test is a pattern a smoltcp user writes, and
//! checks the answers smoltcp gives.
//!
//! Where smoltcp's program and the port differ:
//! - A listening socket that becomes the connection is a listener and the
//!   stream `net.accept` gives. smoltcp's `listen` on a new socket, once
//!   the last one was taken, is the listener listening again, which
//!   `accept` does; a server with one listening socket and no second
//!   `listen` closes the listener once it took its connection.
//! - smoltcp's `close` is the view's `shutdown`; its `abort` and the set's
//!   `remove` are `net.abort`, which takes the handle, so no later call can
//!   name the removed socket (the compiler refuses it).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::CookieKey;
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp::{self, TcpStatus};
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint};
use fictionet_net::{Error, Net, OwnedNet, TcpListener, TcpStream};

use super::memory::net_tcp_only;

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

struct Pipe {
    rx: Shared,
    tx: Shared,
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
        let packet = core::mem::take(&mut self.frame);
        self.tx.borrow_mut().push_back(packet);
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            ..DeviceCapabilities::default()
        }
    }
}

/// The network at 10.0.0.`last`: three TCP rows of 4096-octet buffers,
/// UDP ports drawn from `[last; 32]`.
fn net(device: &mut Pipe, last: u8, cookie_key: Option<CookieKey>) -> OwnedNet {
    let mut config = super::net_config_of(HardwareAddress::Ip, 0x5eed + u64::from(last), last);
    if let Some(key) = cookie_key {
        config = config.cookie_key(key);
    }
    let mut net = Net::builder(config)
        .limits(net_tcp_only(3, 4096))
        .build(device, Instant::from_millis(0))
        .unwrap();
    net.iface_mut()
        .update_ip_addrs(|a| {
            a.push(IpCidr::new(IpAddress::v4(10, 0, 0, last), 24).unwrap())
                .unwrap()
        })
        .unwrap();
    net
}

const SERVER: IpAddress = IpAddress::v4(10, 0, 0, 2);

struct World {
    a: OwnedNet,
    b: OwnedNet,
    da: Pipe,
    db: Pipe,
    now: i64,
}

impl World {
    fn new() -> Self {
        Self::with_server_cookie_key(None)
    }

    /// The server network `b` built with `key` (`Config::cookie_key`).
    fn with_server_cookie_key(key: Option<CookieKey>) -> Self {
        let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let mut da = Pipe {
            frame: Vec::new(),
            rx: x.clone(),
            tx: y.clone(),
        };
        let mut db = Pipe {
            frame: Vec::new(),
            rx: y,
            tx: x,
        };
        let a = net(&mut da, 1, None);
        let b = net(&mut db, 2, key);
        World {
            a,
            b,
            da,
            db,
            now: 0,
        }
    }

    fn settle(&mut self) {
        let now = Instant::from_millis(self.now);
        for _ in 0..100 {
            self.a.poll(now, &mut self.da);
            self.b.poll(now, &mut self.db);
            if self.da.rx.borrow().is_empty() && self.db.rx.borrow().is_empty() {
                return;
            }
        }
        panic!("the link never went quiet");
    }

    /// As `settle`, and answers how many segments with RST the server sent
    /// to the client's port `port`.
    fn settle_counting_resets_to(&mut self, port: u16) -> usize {
        let now = Instant::from_millis(self.now);
        let mut resets = 0;
        for _ in 0..100 {
            resets += self
                .da
                .rx
                .borrow()
                .iter()
                .filter(|p| p.len() >= 40 && p[9] == 6)
                .filter(|p| {
                    let at = usize::from(p[0] & 0x0f) * 4;
                    p.len() >= at + 14
                        && u16::from_be_bytes([p[at + 2], p[at + 3]]) == port
                        && p[at + 13] & 0x04 != 0
                })
                .count();
            self.a.poll(now, &mut self.da);
            self.b.poll(now, &mut self.db);
            if self.da.rx.borrow().is_empty() && self.db.rx.borrow().is_empty() {
                return resets;
            }
        }
        panic!("the link never went quiet");
    }

    /// Advances the clock in 100 ms steps, settling each, until the
    /// connection `listener` takes has received `want` octets or `limit`
    /// ms pass; answers what it received, and the connection once taken.
    fn receive_within(
        &mut self,
        listener: &mut TcpListener,
        want: usize,
        limit: i64,
    ) -> (Vec<u8>, Option<TcpStream>) {
        let mut got = Vec::new();
        let mut next = None;
        let start = self.now;
        loop {
            if next.is_none() {
                next = self.b.accept(listener).unwrap();
            }
            if let Some(n) = &next {
                let mut buf = [0; 16];
                if let Ok(k) = self.b.tcp_mut(n).recv(&mut buf) {
                    got.extend_from_slice(&buf[..k]);
                }
            }
            if got.len() >= want || self.now >= start + limit {
                return (got, next);
            }
            self.now += 100;
            self.settle();
        }
    }

    /// smoltcp's `add` then `connect`: one call.
    fn client(&mut self, port: u16) -> TcpStream {
        let remote = IpEndpoint::new(SERVER, 80);
        self.a
            .connect_with(remote, port, |o| o.ack_delay = None)
            .unwrap()
    }

    /// smoltcp's `add` then `listen`: the server listening on `port`.
    fn listener(&mut self, port: u16) -> TcpListener {
        self.b.listen_with(port, |o| o.ack_delay = None).unwrap()
    }

    /// The connection `listener` took.
    fn accept(&mut self, listener: &mut TcpListener) -> TcpStream {
        self.b
            .accept(listener)
            .unwrap()
            .expect("the listener took a connection")
    }

    /// The connection `listener` took; the listener, the port's only
    /// socket in smoltcp's program, listens no more.
    fn accept_only(&mut self, mut listener: TcpListener) -> TcpStream {
        let stream = self.accept(&mut listener);
        self.b.close(listener).unwrap();
        stream
    }

    fn ca(&mut self, h: &TcpStream) -> TcpStatus {
        self.a.tcp(h).status().unwrap()
    }

    fn sb_(&mut self, h: &TcpStream) -> TcpStatus {
        self.b.tcp(h).status().unwrap()
    }

    /// The status of the row `listener` listens on.
    fn sl(&self, listener: &TcpListener) -> Option<TcpStatus> {
        self.b.listener(listener).status().unwrap()
    }
}

/// smoltcp's acceptor pool: several sockets listen on one port, and each
/// SYN that arrives takes one of them, even two SYNs in one poll.
#[test]
fn two_listeners_on_one_port_take_two_connections() {
    let mut w = World::new();
    let mut listeners = Vec::new();
    for _ in 0..2 {
        listeners.push(w.listener(80));
    }
    let c1 = w.client(10001);
    let c2 = w.client(10002);
    w.settle();
    w.settle();
    assert_eq!(w.ca(&c1).state, tcp::State::Established);
    assert_eq!(w.ca(&c2).state, tcp::State::Established);
    for l in &mut listeners {
        let h = w.accept(l);
        assert_eq!(w.sb_(&h).state, tcp::State::Established);
    }
}

/// A smoltcp server listens with one socket, and calls `listen` on a new
/// socket once that one is taken (here: `accept` takes the connection and
/// the listener listens again). A client that connects in between is
/// answered with a cookie (the server has a cookie key) and its data reaches
/// the new socket once it listens.
#[test]
fn a_port_keeps_listening_while_its_only_socket_is_established() {
    let mut w = World::with_server_cookie_key(Some(CookieKey::new([23; 32])));
    let mut listener = w.listener(80);
    let c1 = w.client(10001);
    w.settle();
    assert_eq!(w.sl(&listener).unwrap().state, tcp::State::Established);

    let c2 = w.client(10002);
    w.settle();
    assert_eq!(w.ca(&c2).state, tcp::State::Established);

    let first = w.accept(&mut listener);
    assert_eq!(w.a.tcp_mut(&c2).send(b"second"), Ok(6));
    w.settle();
    let (data, next) = w.receive_within(&mut listener, 6, 10_000);
    let next_state = next.as_ref().map(|n| w.b.tcp(n).status().unwrap().state);
    assert_eq!(
        data,
        b"second",
        "c2 {:?}, next {:?}",
        w.ca(&c2).state,
        next_state
    );
    assert_eq!(w.sb_(&first).remote, w.ca(&c1).local);
}

/// As above, with the client's data sent while no socket listens: it waits
/// out three seconds of window probes without a reset, then reaches the
/// socket that listens next.
#[test]
fn data_sent_before_the_next_listen_arrives_after_it() {
    let mut w = World::with_server_cookie_key(Some(CookieKey::new([23; 32])));
    let mut listener = w.listener(80);
    let c1 = w.client(10001);
    w.settle();
    assert_eq!(w.sl(&listener).unwrap().state, tcp::State::Established);

    let c2 = w.client(10002);
    w.settle();
    assert_eq!(w.ca(&c2).state, tcp::State::Established);
    assert_eq!(w.a.tcp_mut(&c2).send(b"second"), Ok(6));
    let mut resets = w.settle_counting_resets_to(10002);
    let start = w.now;
    while w.now < start + 3_000 {
        w.now += 100;
        resets += w.settle_counting_resets_to(10002);
    }
    assert_eq!(w.ca(&c2).state, tcp::State::Established);
    assert_eq!(resets, 0, "the server reset c2 while no socket listened");

    let first = w.accept(&mut listener);
    let mut got = Vec::new();
    let mut next = None;
    let start = w.now;
    loop {
        resets += w.settle_counting_resets_to(10002);
        if next.is_none() {
            next = w.b.accept(&mut listener).unwrap();
        }
        if let Some(n) = &next {
            let mut buf = [0; 16];
            if let Ok(k) = w.b.tcp_mut(n).recv(&mut buf) {
                got.extend_from_slice(&buf[..k]);
            }
        }
        if got.len() >= 6 || w.now >= start + 10_000 {
            break;
        }
        w.now += 100;
    }
    let next_state = next.as_ref().map(|n| w.b.tcp(n).status().unwrap().state);
    assert_eq!(
        got,
        b"second",
        "c2 {:?}, resets to c2 {resets}, next {:?}",
        w.ca(&c2).state,
        next_state
    );
    assert_eq!(w.sb_(&first).remote, w.ca(&c1).local);
}

/// Without a cookie key nothing changes: a client that connects while the
/// port's only socket is established is reset (RFC 9293 3.10.7.1).
#[test]
fn without_a_cookie_key_a_busy_port_resets_the_next_client() {
    let mut w = World::new();
    let listener = w.listener(80);
    let _c1 = w.client(10001);
    w.settle();
    let first = w.accept_only(listener);
    assert_eq!(w.sb_(&first).state, tcp::State::Established);

    let c2 = w.client(10002);
    let resets = w.settle_counting_resets_to(10002);
    assert_eq!(resets, 1, "the server's answer to c2's SYN is a reset");
    assert_eq!(w.ca(&c2).state, tcp::State::Closed);
}

/// A server closes its connection and listens again, the loop every
/// smoltcp server example runs (there on the same socket; here the
/// listener, which listens again once it handed the connection over).
#[test]
fn a_server_listens_again_after_its_connection_closes() {
    let mut w = World::new();
    let mut listener = w.listener(80);
    let c1 = w.client(10001);
    w.settle();
    let server = w.accept(&mut listener);
    assert_eq!(w.sb_(&server).state, tcp::State::Established);
    // The client closes first; the server reads the end, closes, and its
    // socket ends CLOSED (LAST-ACK acknowledged).
    w.a.tcp_mut(&c1).shutdown().unwrap();
    w.settle();
    let mut buf = [0u8; 16];
    assert_eq!(w.b.tcp_mut(&server).recv(&mut buf), Err(Error::Finished));
    w.b.tcp_mut(&server).shutdown().unwrap();
    w.settle();
    assert_eq!(w.sb_(&server).state, tcp::State::Closed);
    assert!(!w.sb_(&server).is_open);
    w.b.close(server).unwrap();
    assert!(w.b.listener(&listener).is_listening().unwrap());
    let c2 = w.client(10002);
    w.settle();
    assert_eq!(w.ca(&c2).state, tcp::State::Established);
    let server = w.accept(&mut listener);
    assert_eq!(w.sb_(&server).state, tcp::State::Established);
    assert_eq!(w.a.tcp_mut(&c2).send(b"hello"), Ok(5));
    w.settle();
    assert_eq!(w.b.tcp_mut(&server).recv(&mut buf), Ok(5));
    assert_eq!(&buf[..5], b"hello");
}

/// Two clients that let the interface choose the port get two different
/// ports, and both connect.
#[test]
fn two_ephemeral_clients_connect() {
    let mut w = World::new();
    let mut listeners = Vec::new();
    for _ in 0..2 {
        listeners.push(w.listener(80));
    }
    let c1 = w.client(0);
    let c2 = w.client(0);
    let p1 = w.ca(&c1).local.unwrap().port;
    let p2 = w.ca(&c2).local.unwrap().port;
    assert_ne!(p1, p2);
    w.settle();
    assert_eq!(w.ca(&c1).state, tcp::State::Established);
    assert_eq!(w.ca(&c2).state, tcp::State::Established);
}

/// The peer's abort reaches the socket as smoltcp reports it: CLOSED, and
/// reads and writes refused with `InvalidState`.
#[test]
fn a_reset_from_the_peer_closes_the_socket() {
    let mut w = World::new();
    let mut listener = w.listener(80);
    let c = w.client(10001);
    w.settle();
    let server = w.accept(&mut listener);
    w.b.abort(server).unwrap();
    w.settle();
    assert_eq!(w.ca(&c).state, tcp::State::Closed);
    assert!(!w.ca(&c).is_open);
    assert!(!w.ca(&c).may_send);
    assert!(!w.ca(&c).may_recv);
    let mut buf = [0u8; 4];
    assert_eq!(w.a.tcp_mut(&c).recv(&mut buf), Err(Error::InvalidState));
    assert_eq!(w.a.tcp_mut(&c).send(b"x"), Err(Error::InvalidState));
}

/// Data the peer sent before its FIN is all read, then `Finished`; the
/// socket can still send in CLOSE-WAIT, as smoltcp's.
#[test]
fn data_then_fin_reads_then_finished_and_close_wait_sends() {
    let mut w = World::new();
    let mut listener = w.listener(80);
    let c = w.client(10001);
    w.settle();
    let server = w.accept(&mut listener);
    assert_eq!(w.a.tcp_mut(&c).send(b"abc"), Ok(3));
    w.a.tcp_mut(&c).shutdown().unwrap();
    w.settle();
    assert_eq!(w.sb_(&server).state, tcp::State::CloseWait);
    assert!(w.sb_(&server).may_recv);
    assert!(w.sb_(&server).can_recv);
    assert!(w.sb_(&server).may_send);
    let mut buf = [0u8; 8];
    assert_eq!(w.b.tcp_mut(&server).recv(&mut buf), Ok(3));
    assert!(!w.sb_(&server).may_recv);
    assert_eq!(w.b.tcp_mut(&server).recv(&mut buf), Err(Error::Finished));
    assert_eq!(w.b.tcp_mut(&server).send(b"bye"), Ok(3));
    w.b.tcp_mut(&server).shutdown().unwrap();
    assert!(!w.sb_(&server).may_send);
    w.settle();
    assert_eq!(w.a.tcp_mut(&c).recv(&mut buf), Ok(3));
    assert_eq!(&buf[..3], b"bye");
    assert_eq!(w.a.tcp_mut(&c).recv(&mut buf), Err(Error::Finished));
    assert_eq!(w.ca(&c).state, tcp::State::TimeWait);
    assert!(!w.ca(&c).is_open);
    assert!(!w.ca(&c).is_active);
}

/// An idle connection needs no poll; data sent and not acknowledged
/// needs one by its retransmission timeout.
#[test]
fn poll_at_idle_and_with_data_in_flight() {
    let mut w = World::new();
    let _server = w.listener(80);
    let c = w.client(10001);
    w.settle();
    let now = Instant::from_millis(w.now);
    assert_eq!(w.a.poll_at(now), None, "client idle");
    assert_eq!(w.b.poll_at(now), None, "server idle");
    assert_eq!(w.a.tcp_mut(&c).send(b"abc"), Ok(3));
    assert_eq!(w.a.poll_at(now), Some(now));
    w.a.poll(now, &mut w.da);
    // The segment is lost.
    w.db.rx.borrow_mut().clear();
    let at = w.a.poll_at(now).expect("a retransmission is due");
    assert!(at > now);
    assert!(at <= now + fictionet_net::time::Duration::from_secs(3));
}

/// Removing the socket of an open connection from its set is ABORT
/// (`net.abort`): the peer gets the reset at once (RFC 9293 section
/// 3.10.5), the handle is gone with it (the compiler refuses a later call
/// on it), and a new socket in the freed place starts clean.
#[test]
fn a_removed_socket_s_connection_is_reset() {
    let mut w = World::new();
    let listener = w.listener(80);
    let c = w.client(10001);
    w.settle();
    let server = w.accept_only(listener);
    w.b.abort(server).unwrap();
    let server2 = w.listener(81);
    w.now += 1;
    w.settle();
    assert_eq!(
        w.ca(&c).state,
        tcp::State::Closed,
        "the peer took the reset"
    );
    assert_eq!(w.sl(&server2).unwrap().state, tcp::State::Listen);
}

/// The ephemeral port `connect` takes for a local port of zero is one no
/// other connection to the same remote uses (RFC 6056 section 3.3.1,
/// Algorithm 1: the port drawn is used only when `check_suitable_port`
/// finds the four-tuple free). smoltcp's other order, `add` and the
/// interface's context taken before `connect`, is the same one call here.
#[test]
fn an_ephemeral_port_is_not_one_a_connection_to_the_remote_uses() {
    // The port a fresh interface draws first.
    let mut probe = World::new();
    let first = probe.client(0);
    let drawn = probe.ca(&first).local.unwrap().port;
    // The same interface, with a connection already on that port.
    let mut w = World::new();
    let _l1 = w.listener(80);
    let _l2 = w.listener(80);
    let a = w.client(drawn);
    let b = w.client(0);
    w.settle();
    let pa = w.ca(&a).local.unwrap();
    let pb = w.ca(&b).local.unwrap();
    assert_ne!(pa, pb, "two connections on one four-tuple");
    assert_eq!(pa.port, drawn);
    assert_eq!(w.ca(&a).state, tcp::State::Established);
    assert_eq!(w.ca(&b).state, tcp::State::Established);
}
