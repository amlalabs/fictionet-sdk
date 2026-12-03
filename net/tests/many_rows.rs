//! Many open connections in one set, all idle but one: the one keeps every
//! duty a connection has with no help from the others (an owed ACK, a
//! user's SEND, a retransmission when its timer runs out, keep-alives, the
//! end of TIME-WAIT), wherever it sits among the rows.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::{Config, Interface, SocketHandle, SocketSet};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::tcp;
use fictionet_net::time::{Duration, Instant};
use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr};

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

/// One end of the link; what it sends is dropped while `drop` is set.
struct Pipe {
    rx: Shared,
    tx: Shared,
    drop: Rc<RefCell<bool>>,
    sent: Rc<RefCell<usize>>,
}

struct Rx(Vec<u8>);
struct Tx(Shared, Rc<RefCell<bool>>, Rc<RefCell<usize>>);

impl RxToken for Rx {
    fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
        f(&self.0)
    }
}

impl TxToken for Tx {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
        let mut packet = vec![0; len];
        let r = f(&mut packet);
        *self.2.borrow_mut() += 1;
        if !*self.1.borrow() {
            self.0.borrow_mut().push_back(packet);
        }
        r
    }
}

impl Device for Pipe {
    type RxToken<'a> = Rx;
    type TxToken<'a> = Tx;
    fn receive(&mut self, _: Instant) -> Option<(Rx, Tx)> {
        let p = self.rx.borrow_mut().pop_front()?;
        Some((
            Rx(p),
            Tx(self.tx.clone(), self.drop.clone(), self.sent.clone()),
        ))
    }
    fn transmit(&mut self, _: Instant) -> Option<Tx> {
        Some(Tx(self.tx.clone(), self.drop.clone(), self.sent.clone()))
    }
    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = Medium::Ip;
        caps.max_transmission_unit = 1500;
        caps
    }
}

fn iface(device: &mut Pipe, last: u8) -> Interface {
    let mut iface = Interface::new(
        Config::new(HardwareAddress::Ip),
        device,
        Instant::from_millis(0),
    );
    iface.update_ip_addrs(|a| {
        a.push(IpCidr::new(IpAddress::v4(10, 0, 0, last), 24))
            .unwrap()
    });
    iface
}

struct World {
    a: Interface,
    b: Interface,
    da: Pipe,
    db: Pipe,
    sa: SocketSet<'static>,
    sb: SocketSet<'static>,
    clients: Vec<SocketHandle>,
    servers: Vec<SocketHandle>,
    now: i64,
}

fn socket() -> tcp::Socket<'static> {
    let mut s = tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 2048]),
        tcp::SocketBuffer::new(vec![0; 2048]),
    );
    s.set_ack_delay(None);
    s
}

impl World {
    /// `n` connections from `a` to `b`, open.
    fn new(n: usize) -> Self {
        let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let mut da = Pipe {
            rx: x.clone(),
            tx: y.clone(),
            drop: Rc::new(RefCell::new(false)),
            sent: Rc::new(RefCell::new(0)),
        };
        let mut db = Pipe {
            rx: y,
            tx: x,
            drop: Rc::new(RefCell::new(false)),
            sent: Rc::new(RefCell::new(0)),
        };
        let mut a = iface(&mut da, 1);
        let b = iface(&mut db, 2);
        let mut sa = SocketSet::new(vec![]);
        let mut sb = SocketSet::new(vec![]);
        let mut servers = Vec::new();
        let mut clients = Vec::new();
        for _ in 0..n {
            let mut s = socket();
            s.listen(80).unwrap();
            servers.push(sb.add(s));
        }
        for i in 0..n {
            let mut c = socket();
            c.connect(
                a.context(),
                (IpAddress::v4(10, 0, 0, 2), 80),
                10000 + i as u16,
            )
            .unwrap();
            clients.push(sa.add(c));
        }
        let mut w = World {
            a,
            b,
            da,
            db,
            sa,
            sb,
            clients,
            servers,
            now: 0,
        };
        for _ in 0..4 {
            w.settle();
        }
        for c in &w.clients {
            assert_eq!(
                w.sa.get::<tcp::Socket<'_>>(*c).state(),
                tcp::State::Established
            );
        }
        w
    }

    /// Polls both ends at the current time until the link is quiet. Touches
    /// no socket.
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

    /// Moves the clock on by `ms` in steps of `step`, settling at each.
    fn run_for(&mut self, ms: i64, step: i64) {
        let end = self.now + ms;
        while self.now < end {
            self.now += step;
            self.settle();
        }
    }

    /// What the server socket `k` holds, read.
    fn read_server(&mut self, k: usize) -> Vec<u8> {
        let mut out = vec![0; 4096];
        let s = self.sb.get_mut::<tcp::Socket<'_>>(self.servers[k]);
        let n = if s.can_recv() {
            s.recv_slice(&mut out).unwrap()
        } else {
            0
        };
        out.truncate(n);
        out
    }

    fn client(&self, k: usize) -> &tcp::Socket<'static> {
        self.sa.get::<tcp::Socket<'_>>(self.clients[k])
    }
}

/// The places tried: among 100 connections the last but two and the
/// first, among 70 the first of the second word of marks, among 600 (more
/// than one slot to each mark) the last but two and the fourth.
const PLACES: [(usize, usize); 5] = [(100, 97), (100, 0), (70, 64), (600, 597), (600, 3)];

/// A user's SEND on the connection at `k` of `n`, and the ACK it is owed.
fn send(n: usize, k: usize) {
    let mut w = World::new(n);
    let c = w.clients[k];
    w.now += 1;
    assert_eq!(
        w.sa.get_mut::<tcp::Socket<'_>>(c)
            .send_slice(b"one")
            .unwrap(),
        3
    );
    w.settle();
    assert_eq!(w.read_server(k), b"one");
    assert_eq!(w.client(k).send_queue(), 0, "the data was acknowledged");
    let s = w.servers[k];
    assert_eq!(
        w.sb.get_mut::<tcp::Socket<'_>>(s)
            .send_slice(b"back")
            .unwrap(),
        4
    );
    w.settle();
    let mut out = [0; 8];
    let got =
        w.sa.get_mut::<tcp::Socket<'_>>(c)
            .recv_slice(&mut out)
            .unwrap();
    assert_eq!(&out[..got], b"back");
    // The other connections still carry data.
    let j = if k == 0 { 1 } else { k - 1 };
    w.now += 1;
    let other = w.clients[j];
    assert_eq!(
        w.sa.get_mut::<tcp::Socket<'_>>(other)
            .send_slice(b"three")
            .unwrap(),
        5
    );
    w.settle();
    assert_eq!(w.read_server(j), b"three");
}

/// A segment lost on the wire is sent again when the retransmission timer
/// runs out, with nothing touching the connection meanwhile.
fn retransmit(n: usize, k: usize) {
    let mut w = World::new(n);
    let c = w.clients[k];
    w.now += 1;
    assert_eq!(
        w.sa.get_mut::<tcp::Socket<'_>>(c)
            .send_slice(b"two")
            .unwrap(),
        3
    );
    *w.da.drop.borrow_mut() = true;
    w.settle();
    *w.da.drop.borrow_mut() = false;
    assert_eq!(w.client(k).send_queue(), 3, "the segment was lost");
    w.run_for(5_000, 50);
    assert_eq!(w.read_server(k), b"two", "retransmitted");
    assert_eq!(w.client(k).send_queue(), 0);
}

/// Keep-alives on an idle connection.
fn keep_alive(n: usize, k: usize) {
    let mut w = World::new(n);
    let c = w.clients[k];
    w.sa.get_mut::<tcp::Socket<'_>>(c)
        .set_keep_alive(Some(Duration::from_millis(1_000)));
    w.settle();
    let before = *w.da.sent.borrow();
    w.run_for(10_000, 100);
    let probes = *w.da.sent.borrow() - before;
    assert!(probes >= 5, "keep-alives sent: {probes}");
}

/// TIME-WAIT ends by itself.
fn time_wait(n: usize, k: usize) {
    let mut w = World::new(n);
    let c = w.clients[k];
    w.sa.get_mut::<tcp::Socket<'_>>(c).close();
    w.settle();
    let s = w.servers[k];
    w.sb.get_mut::<tcp::Socket<'_>>(s).close();
    w.settle();
    assert_eq!(w.client(k).state(), tcp::State::TimeWait);
    w.run_for(250_000, 1_000);
    assert_eq!(w.client(k).state(), tcp::State::Closed, "TIME-WAIT expired");
}

#[test]
fn a_send_and_its_ack_among_many_connections() {
    for (n, k) in PLACES {
        send(n, k);
    }
}

#[test]
fn a_retransmission_among_many_connections() {
    for (n, k) in PLACES {
        retransmit(n, k);
    }
}

#[test]
fn keep_alives_among_many_connections() {
    for (n, k) in PLACES {
        keep_alive(n, k);
    }
}

#[test]
fn time_wait_ends_among_many_connections() {
    for (n, k) in PLACES {
        time_wait(n, k);
    }
}

/// Among 70 connections, a poll in which nothing arrives and nothing is
/// sent still reports a socket change when a row changed (here the last
/// row's and a middle row's TIME-WAIT running out), and the poll after it
/// reports none: every row's mark is read and cleared.
#[test]
fn a_poll_reports_a_change_in_any_row_once() {
    use fictionet_net::iface::PollResult;
    let n = 70;
    let mut w = World::new(n);
    for k in [n - 1, 33] {
        let (s, c) = (w.servers[k], w.clients[k]);
        w.sb.get_mut::<tcp::Socket<'_>>(s).close();
        w.now += 1;
        w.settle();
        w.sa.get_mut::<tcp::Socket<'_>>(c).close();
        w.now += 1;
        w.settle();
        assert_eq!(w.sb.get::<tcp::Socket<'_>>(s).state(), tcp::State::TimeWait);
        w.now += 300_000;
        let now = Instant::from_millis(w.now);
        let sent = *w.db.sent.borrow();
        assert_eq!(
            w.b.poll(now, &mut w.db, &mut w.sb),
            PollResult::SocketStateChanged,
            "server {k} left TIME-WAIT"
        );
        assert_eq!(*w.db.sent.borrow(), sent, "nothing was sent");
        assert_eq!(w.sb.get::<tcp::Socket<'_>>(s).state(), tcp::State::Closed);
        assert_eq!(w.b.poll(now, &mut w.db, &mut w.sb), PollResult::None);
    }
}

/// Every client sends a few octets; each server socket reads exactly what
/// its own client sent (the server sockets were made in client order, so
/// server `k` holds client `k`'s connection).
fn each_reaches_its_own(w: &mut World, round: u8) {
    for k in 0..w.clients.len() {
        let c = w.clients[k];
        if w.sa.get::<tcp::Socket<'_>>(c).state() != tcp::State::Established {
            continue;
        }
        w.now += 1;
        let text = [round, k as u8, (k >> 8) as u8];
        assert_eq!(
            w.sa.get_mut::<tcp::Socket<'_>>(c)
                .send_slice(&text)
                .unwrap(),
            3
        );
        w.settle();
        assert_eq!(w.read_server(k), text, "server {k}, round {round}");
    }
}

/// Sockets leave the set from the middle of the rows, others take their
/// slots and connect, one socket is replaced in place by a new one, and one
/// is aborted and connected again on new ends: each connection's segments
/// still reach its own socket on both ends (the host's flow index follows
/// sockets the set adds and removes and ends `connect` writes).
#[test]
fn removed_added_replaced_and_reconnected_sockets_keep_their_segments() {
    let n = 40;
    let mut w = World::new(n);
    each_reaches_its_own(&mut w, 1);
    // Clients 5, 6 and 20 leave; their servers are aborted and listen
    // again. New clients take the free slots, from new ports.
    for (round, &k) in [5usize, 6, 20].iter().enumerate() {
        let _ = w.sa.remove(w.clients[k]);
        let s = w.sb.get_mut::<tcp::Socket<'_>>(w.servers[k]);
        s.abort();
        w.settle();
        w.sb.get_mut::<tcp::Socket<'_>>(w.servers[k])
            .listen(80)
            .unwrap();
        // Only this server listens, so the new client's SYN reaches it.
        let mut c = socket();
        c.connect(
            w.a.context(),
            (IpAddress::v4(10, 0, 0, 2), 80),
            20000 + round as u16,
        )
        .unwrap();
        w.clients[k] = w.sa.add(c);
        w.now += 1;
        w.settle();
        assert_eq!(w.client(k).state(), tcp::State::Established, "client {k}");
    }
    each_reaches_its_own(&mut w, 2);
    // Client 30's socket is replaced in place by a new one that connects
    // from a new port; its old server listens again.
    {
        w.sb.get_mut::<tcp::Socket<'_>>(w.servers[30]).abort();
        w.settle();
        w.sb.get_mut::<tcp::Socket<'_>>(w.servers[30])
            .listen(80)
            .unwrap();
        let mut c = socket();
        c.connect(w.a.context(), (IpAddress::v4(10, 0, 0, 2), 80), 30000)
            .unwrap();
        *w.sa.get_mut::<tcp::Socket<'_>>(w.clients[30]) = c;
        w.now += 1;
        w.settle();
        assert_eq!(w.client(30).state(), tcp::State::Established);
    }
    each_reaches_its_own(&mut w, 3);
    // Client 12 is aborted and connects again from a new port, the same
    // socket.
    {
        w.sa.get_mut::<tcp::Socket<'_>>(w.clients[12]).abort();
        w.settle();
        w.sb.get_mut::<tcp::Socket<'_>>(w.servers[12]).abort();
        w.settle();
        w.sb.get_mut::<tcp::Socket<'_>>(w.servers[12])
            .listen(80)
            .unwrap();
        let cx = w.a.context();
        w.sa.get_mut::<tcp::Socket<'_>>(w.clients[12])
            .connect(cx, (IpAddress::v4(10, 0, 0, 2), 80), 31000)
            .unwrap();
        w.now += 1;
        w.settle();
        assert_eq!(w.client(12).state(), tcp::State::Established);
    }
    each_reaches_its_own(&mut w, 4);
}
