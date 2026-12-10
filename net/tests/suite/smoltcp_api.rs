//! Programs written against smoltcp 0.14's socket API, run on two
//! interfaces joined by an in-memory IP link: each test is a pattern a
//! smoltcp user writes, and checks the answers smoltcp gives.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::{CookieKey, Interface, SocketHandle, SocketSet};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::tcp;
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr};

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

struct Pipe {
    rx: Shared,
    tx: Shared,
}

struct Rx(Vec<u8>);
struct Tx(Shared);

impl RxToken for Rx {
    fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
        f(&self.0)
    }
}

impl TxToken for Tx {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
        let mut packet = vec![0; len];
        let r = f(&mut packet);
        self.0.borrow_mut().push_back(packet);
        r
    }
}

impl Device for Pipe {
    type RxToken<'a> = Rx;
    type TxToken<'a> = Tx;
    fn receive(&mut self, _: Instant) -> Option<(Rx, Tx)> {
        let p = self.rx.borrow_mut().pop_front()?;
        Some((Rx(p), Tx(self.tx.clone())))
    }
    fn transmit(&mut self, _: Instant) -> Option<Tx> {
        Some(Tx(self.tx.clone()))
    }
    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = Medium::Ip;
        caps.max_transmission_unit = 1500;
        caps
    }
}

fn iface(device: &mut Pipe, last: u8, cookie_key: Option<CookieKey>) -> Interface {
    let mut config = super::config_of(HardwareAddress::Ip, 0x5eed + u64::from(last));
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

const SERVER: IpAddress = IpAddress::v4(10, 0, 0, 2);

/// As smoltcp's: `update_ip_addrs` panics on an address a host may not
/// hold (RFC 1122 section 3.2.1.3), here a loopback address.
#[test]
#[should_panic(expected = "an address a host may not hold")]
fn update_ip_addrs_panics_on_an_address_a_host_may_not_hold() {
    let mut device = Pipe {
        rx: Shared::default(),
        tx: Shared::default(),
    };
    let mut iface = iface(&mut device, 1, None);
    iface.update_ip_addrs(|a| a.push(IpCidr::new(IpAddress::v4(127, 0, 0, 1), 8)).unwrap());
}

struct World {
    a: Interface,
    b: Interface,
    da: Pipe,
    db: Pipe,
    sa: SocketSet<'static>,
    sb: SocketSet<'static>,
    now: i64,
}

fn tcp_socket() -> tcp::Socket<'static> {
    let mut s = tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 4096]),
        tcp::SocketBuffer::new(vec![0; 4096]),
    );
    s.set_ack_delay(None);
    s
}

impl World {
    fn new() -> Self {
        Self::with_server_cookie_key(None)
    }

    /// The server interface `b` built with `key` (`Config::with_cookie_key`).
    fn with_server_cookie_key(key: Option<CookieKey>) -> Self {
        let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let mut da = Pipe {
            rx: x.clone(),
            tx: y.clone(),
        };
        let mut db = Pipe { rx: y, tx: x };
        let a = iface(&mut da, 1, None);
        let b = iface(&mut db, 2, key);
        World {
            a,
            b,
            da,
            db,
            sa: SocketSet::new(vec![]),
            sb: SocketSet::new(vec![]),
            now: 0,
        }
    }

    fn settle(&mut self) {
        let now = Instant::from_millis(self.now);
        for _ in 0..100 {
            self.a.poll(now, &mut self.da, &mut self.sa);
            self.b.poll(now, &mut self.db, &mut self.sb);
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
            self.a.poll(now, &mut self.da, &mut self.sa);
            self.b.poll(now, &mut self.db, &mut self.sb);
            if self.da.rx.borrow().is_empty() && self.db.rx.borrow().is_empty() {
                return resets;
            }
        }
        panic!("the link never went quiet");
    }

    /// Advances the clock in 100 ms steps, settling each, until `next` has
    /// received `want` octets or `limit` ms pass; answers what it received.
    fn receive_within(&mut self, next: SocketHandle, want: usize, limit: i64) -> Vec<u8> {
        let mut got = Vec::new();
        let start = self.now;
        loop {
            let mut buf = [0; 16];
            if let Ok(n) = self.sb_(next).recv_slice(&mut buf) {
                got.extend_from_slice(&buf[..n]);
            }
            if got.len() >= want || self.now >= start + limit {
                return got;
            }
            self.now += 100;
            self.settle();
        }
    }

    fn client(&mut self, port: u16) -> SocketHandle {
        let mut c = tcp_socket();
        c.connect(self.a.context(), (SERVER, 80), port).unwrap();
        self.sa.add(c)
    }

    fn ca(&mut self, h: SocketHandle) -> &mut tcp::Member<'static> {
        self.sa.get_mut::<tcp::Socket<'static>>(h)
    }

    fn sb_(&mut self, h: SocketHandle) -> &mut tcp::Member<'static> {
        self.sb.get_mut::<tcp::Socket<'static>>(h)
    }
}

/// smoltcp's acceptor pool: several sockets listen on one port, and each
/// SYN that arrives takes one of them, even two SYNs in one poll.
#[test]
fn two_listeners_on_one_port_take_two_connections() {
    let mut w = World::new();
    let mut handles = Vec::new();
    for _ in 0..2 {
        let mut s = tcp_socket();
        s.listen(80).unwrap();
        handles.push(w.sb.add(s));
    }
    let c1 = w.client(10001);
    let c2 = w.client(10002);
    w.settle();
    w.settle();
    assert_eq!(w.ca(c1).state(), tcp::State::Established);
    assert_eq!(w.ca(c2).state(), tcp::State::Established);
    for &h in &handles {
        assert_eq!(w.sb_(h).state(), tcp::State::Established);
    }
}

/// A smoltcp server listens with one socket, and calls `listen` on a new
/// socket once that one is taken. A client that connects in between is
/// answered with a cookie (the server has a cookie key) and its data reaches
/// the new socket once it listens.
#[test]
fn a_port_keeps_listening_while_its_only_socket_is_established() {
    let mut w = World::with_server_cookie_key(Some(CookieKey::new([23; 32])));
    let mut first = tcp_socket();
    first.listen(80).unwrap();
    let first = w.sb.add(first);
    let c1 = w.client(10001);
    w.settle();
    assert_eq!(w.sb_(first).state(), tcp::State::Established);

    let c2 = w.client(10002);
    w.settle();
    assert_eq!(w.ca(c2).state(), tcp::State::Established);

    let mut next = tcp_socket();
    next.listen(80).unwrap();
    let next = w.sb.add(next);
    assert_eq!(w.ca(c2).send_slice(b"second"), Ok(6));
    w.settle();
    let data = w.receive_within(next, 6, 10_000);
    assert_eq!(
        data,
        b"second",
        "c2 {:?}, next {:?}",
        w.ca(c2).state(),
        w.sb_(next).state()
    );
    assert_eq!(w.sb_(first).remote_endpoint(), w.ca(c1).local_endpoint());
}

/// As above, with the client's data sent while no socket listens: it waits
/// out three seconds of window probes without a reset, then reaches the
/// socket that listens next.
#[test]
fn data_sent_before_the_next_listen_arrives_after_it() {
    let mut w = World::with_server_cookie_key(Some(CookieKey::new([23; 32])));
    let mut first = tcp_socket();
    first.listen(80).unwrap();
    let first = w.sb.add(first);
    let c1 = w.client(10001);
    w.settle();
    assert_eq!(w.sb_(first).state(), tcp::State::Established);

    let c2 = w.client(10002);
    w.settle();
    assert_eq!(w.ca(c2).state(), tcp::State::Established);
    assert_eq!(w.ca(c2).send_slice(b"second"), Ok(6));
    let mut resets = w.settle_counting_resets_to(10002);
    let start = w.now;
    while w.now < start + 3_000 {
        w.now += 100;
        resets += w.settle_counting_resets_to(10002);
    }
    assert_eq!(w.ca(c2).state(), tcp::State::Established);
    assert_eq!(resets, 0, "the server reset c2 while no socket listened");

    let mut next = tcp_socket();
    next.listen(80).unwrap();
    let next = w.sb.add(next);
    let mut got = Vec::new();
    let start = w.now;
    loop {
        resets += w.settle_counting_resets_to(10002);
        let mut buf = [0; 16];
        if let Ok(n) = w.sb_(next).recv_slice(&mut buf) {
            got.extend_from_slice(&buf[..n]);
        }
        if got.len() >= 6 || w.now >= start + 10_000 {
            break;
        }
        w.now += 100;
    }
    assert_eq!(
        got,
        b"second",
        "c2 {:?}, resets to c2 {resets}, next {:?}",
        w.ca(c2).state(),
        w.sb_(next).state()
    );
    assert_eq!(w.sb_(first).remote_endpoint(), w.ca(c1).local_endpoint());
}

/// Without a cookie key nothing changes: a client that connects while the
/// port's only socket is established is reset (RFC 9293 3.10.7.1).
#[test]
fn without_a_cookie_key_a_busy_port_resets_the_next_client() {
    let mut w = World::new();
    let mut first = tcp_socket();
    first.listen(80).unwrap();
    let first = w.sb.add(first);
    let _c1 = w.client(10001);
    w.settle();
    assert_eq!(w.sb_(first).state(), tcp::State::Established);

    let c2 = w.client(10002);
    let resets = w.settle_counting_resets_to(10002);
    assert_eq!(resets, 1, "the server's answer to c2's SYN is a reset");
    assert_eq!(w.ca(c2).state(), tcp::State::Closed);
}

/// A server closes its connection and listens again on the same socket,
/// the loop every smoltcp server example runs.
#[test]
fn a_server_listens_again_after_its_connection_closes() {
    let mut w = World::new();
    let mut s = tcp_socket();
    s.listen(80).unwrap();
    let server = w.sb.add(s);
    let c1 = w.client(10001);
    w.settle();
    assert_eq!(w.sb_(server).state(), tcp::State::Established);
    // The client closes first; the server reads the end, closes, and its
    // socket ends CLOSED (LAST-ACK acknowledged).
    w.ca(c1).close();
    w.settle();
    let mut buf = [0u8; 16];
    assert_eq!(
        w.sb_(server).recv_slice(&mut buf),
        Err(tcp::RecvError::Finished)
    );
    w.sb_(server).close();
    w.settle();
    assert_eq!(w.sb_(server).state(), tcp::State::Closed);
    assert!(!w.sb_(server).is_open());
    w.sb_(server).listen(80).unwrap();
    let c2 = w.client(10002);
    w.settle();
    assert_eq!(w.ca(c2).state(), tcp::State::Established);
    assert_eq!(w.sb_(server).state(), tcp::State::Established);
    assert_eq!(w.ca(c2).send_slice(b"hello"), Ok(5));
    w.settle();
    assert_eq!(w.sb_(server).recv_slice(&mut buf), Ok(5));
    assert_eq!(&buf[..5], b"hello");
}

/// Two clients that let the interface choose the port get two different
/// ports, and both connect.
#[test]
fn two_ephemeral_clients_connect() {
    let mut w = World::new();
    let mut handles = Vec::new();
    for _ in 0..2 {
        let mut s = tcp_socket();
        s.listen(80).unwrap();
        handles.push(w.sb.add(s));
    }
    let c1 = w.client(0);
    let c2 = w.client(0);
    let p1 = w.ca(c1).local_endpoint().unwrap().port;
    let p2 = w.ca(c2).local_endpoint().unwrap().port;
    assert_ne!(p1, p2);
    w.settle();
    assert_eq!(w.ca(c1).state(), tcp::State::Established);
    assert_eq!(w.ca(c2).state(), tcp::State::Established);
}

/// The peer's abort reaches the socket as smoltcp reports it: CLOSED, and
/// reads and writes refused with `InvalidState`.
#[test]
fn a_reset_from_the_peer_closes_the_socket() {
    let mut w = World::new();
    let mut s = tcp_socket();
    s.listen(80).unwrap();
    let server = w.sb.add(s);
    let c = w.client(10001);
    w.settle();
    w.sb_(server).abort();
    w.settle();
    assert_eq!(w.ca(c).state(), tcp::State::Closed);
    assert!(!w.ca(c).is_open());
    assert!(!w.ca(c).may_send());
    assert!(!w.ca(c).may_recv());
    let mut buf = [0u8; 4];
    assert_eq!(
        w.ca(c).recv_slice(&mut buf),
        Err(tcp::RecvError::InvalidState)
    );
    assert_eq!(w.ca(c).send_slice(b"x"), Err(tcp::SendError::InvalidState));
}

/// Data the peer sent before its FIN is all read, then `Finished`; the
/// socket can still send in CLOSE-WAIT, as smoltcp's.
#[test]
fn data_then_fin_reads_then_finished_and_close_wait_sends() {
    let mut w = World::new();
    let mut s = tcp_socket();
    s.listen(80).unwrap();
    let server = w.sb.add(s);
    let c = w.client(10001);
    w.settle();
    assert_eq!(w.ca(c).send_slice(b"abc"), Ok(3));
    w.ca(c).close();
    w.settle();
    assert_eq!(w.sb_(server).state(), tcp::State::CloseWait);
    assert!(w.sb_(server).may_recv());
    assert!(w.sb_(server).can_recv());
    assert!(w.sb_(server).may_send());
    let mut buf = [0u8; 8];
    assert_eq!(w.sb_(server).recv_slice(&mut buf), Ok(3));
    assert!(!w.sb_(server).may_recv());
    assert_eq!(
        w.sb_(server).recv_slice(&mut buf),
        Err(tcp::RecvError::Finished)
    );
    assert_eq!(w.sb_(server).send_slice(b"bye"), Ok(3));
    w.sb_(server).close();
    assert!(!w.sb_(server).may_send());
    w.settle();
    assert_eq!(w.ca(c).recv_slice(&mut buf), Ok(3));
    assert_eq!(&buf[..3], b"bye");
    assert_eq!(w.ca(c).recv_slice(&mut buf), Err(tcp::RecvError::Finished));
    assert_eq!(w.ca(c).state(), tcp::State::TimeWait);
    assert!(!w.ca(c).is_open());
    assert!(!w.ca(c).is_active());
}

/// An idle connection needs no poll; data sent and not acknowledged
/// needs one by its retransmission timeout.
#[test]
fn poll_at_idle_and_with_data_in_flight() {
    let mut w = World::new();
    let mut s = tcp_socket();
    s.listen(80).unwrap();
    let server = w.sb.add(s);
    let c = w.client(10001);
    w.settle();
    let now = Instant::from_millis(w.now);
    assert_eq!(w.a.poll_at(now, &w.sa), None, "client idle");
    assert_eq!(w.b.poll_at(now, &w.sb), None, "server idle");
    assert_eq!(w.ca(c).send_slice(b"abc"), Ok(3));
    assert_eq!(w.a.poll_at(now, &w.sa), Some(now));
    w.a.poll(now, &mut w.da, &mut w.sa);
    // The segment is lost.
    w.db.rx.borrow_mut().clear();
    let at = w.a.poll_at(now, &w.sa).expect("a retransmission is due");
    assert!(at > now);
    assert!(at <= now + fictionet_net::time::Duration::from_secs(3));
    let _ = server;
}

/// Removing the socket of an open connection from its set is ABORT: the
/// peer gets the reset at once (RFC 9293 section 3.10.5), the socket
/// comes back CLOSED, and a new socket in the freed place starts clean.
#[test]
fn a_removed_socket_s_connection_is_reset() {
    let mut w = World::new();
    let mut s = tcp_socket();
    s.listen(80).unwrap();
    let server = w.sb.add(s);
    let c = w.client(10001);
    w.settle();
    let removed: tcp::Socket<'static> = match w.sb.remove(server) {
        fictionet_net::socket::Socket::Tcp(s) => s,
        _ => panic!("not TCP"),
    };
    assert_eq!(removed.state(), tcp::State::Closed);
    let mut s2 = tcp_socket();
    s2.listen(81).unwrap();
    let server2 = w.sb.add(s2);
    w.now += 1;
    w.settle();
    assert_eq!(
        w.ca(c).state(),
        tcp::State::Closed,
        "the peer took the reset"
    );
    assert_eq!(w.sb_(server2).state(), tcp::State::Listen);
}

/// The ephemeral port `connect` takes for a local port of zero is one no
/// other connection to the same remote uses (RFC 6056 section 3.3.1,
/// Algorithm 1: the port drawn is used only when `check_suitable_port`
/// finds the four-tuple free). A socket's `connect` made before `add` is
/// made at `add`, where the port is drawn again when it is taken.
#[test]
fn an_ephemeral_port_is_not_one_a_connection_to_the_remote_uses() {
    // The port a fresh interface draws first.
    let mut probe = World::new();
    let first = probe.client(0);
    let drawn = probe.ca(first).local_endpoint().unwrap().port;
    // The same interface, with a connection already on that port.
    let mut w = World::new();
    let mut s = tcp_socket();
    s.listen(80).unwrap();
    w.sb.add(s);
    let mut s = tcp_socket();
    s.listen(80).unwrap();
    w.sb.add(s);
    let a = w.client(drawn);
    let b = w.client(0);
    w.settle();
    let pa = w.ca(a).local_endpoint().unwrap();
    let pb = w.ca(b).local_endpoint().unwrap();
    assert_ne!(pa, pb, "two connections on one four-tuple");
    assert_eq!(pa.port, drawn);
    assert_eq!(w.ca(a).state(), tcp::State::Established);
    assert_eq!(w.ca(b).state(), tcp::State::Established);
}

/// The same when the second connection is made after its socket joined
/// the set, smoltcp's usual order: `add`, then `get_mut(..).connect(..)`.
#[test]
fn an_ephemeral_port_drawn_in_the_set_is_not_one_in_use() {
    let mut probe = World::new();
    let first = probe.client(0);
    let drawn = probe.ca(first).local_endpoint().unwrap().port;
    let mut w = World::new();
    let mut s = tcp_socket();
    s.listen(80).unwrap();
    w.sb.add(s);
    let mut s = tcp_socket();
    s.listen(80).unwrap();
    w.sb.add(s);
    let a = w.client(drawn);
    let b = w.sa.add(tcp_socket());
    let cx = w.a.context();
    w.sa.get_mut::<tcp::Socket<'static>>(b)
        .connect(cx, (SERVER, 80), 0)
        .unwrap();
    w.settle();
    assert_ne!(
        w.ca(a).local_endpoint().unwrap(),
        w.ca(b).local_endpoint().unwrap()
    );
    assert_eq!(w.ca(a).state(), tcp::State::Established);
    assert_eq!(w.ca(b).state(), tcp::State::Established);
}
