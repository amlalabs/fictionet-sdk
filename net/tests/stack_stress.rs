//! Two interfaces on one in-memory link under a device that refuses
//! transmit tokens at random, with many TCP connections over IPv4 and IPv6
//! and UDP sockets at once: every byte sent arrives once and in order,
//! every UDP datagram at most once and in order, `poll_at` is never later
//! than the work owed and never asks for a poll forever with nothing to do.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

mod support;

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::{Config, Interface, SocketHandle, SocketSet};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::{tcp, udp};
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv6Address};

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn chance(&mut self, percent: u64) -> bool {
        self.below(100) < percent
    }
}

struct Pipe {
    rx: Shared,
    tx: Shared,
    medium: Medium,
    budget: usize,
    refuse: u64,
    rng: Rng,
    sent: Rc<RefCell<usize>>,
    refused: usize,
}

struct Rx(Vec<u8>);
struct Tx(Shared, Rc<RefCell<usize>>);

impl RxToken for Rx {
    fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
        f(&self.0)
    }
}

impl TxToken for Tx {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
        let mut packet = vec![0; len];
        let r = f(&mut packet);
        *self.1.borrow_mut() += 1;
        self.0.borrow_mut().push_back(packet);
        r
    }
}

impl Device for Pipe {
    type RxToken<'a> = Rx;
    type TxToken<'a> = Tx;
    fn receive(&mut self, _: Instant) -> Option<(Rx, Tx)> {
        let p = self.rx.borrow_mut().pop_front()?;
        Some((Rx(p), Tx(self.tx.clone(), self.sent.clone())))
    }
    fn transmit(&mut self, _: Instant) -> Option<Tx> {
        if self.budget == 0 || self.rng.chance(self.refuse) {
            self.refused += 1;
            return None;
        }
        self.budget -= 1;
        Some(Tx(self.tx.clone(), self.sent.clone()))
    }
    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = self.medium;
        caps.max_transmission_unit = match self.medium {
            Medium::Ethernet => 1514,
            _ => 1500,
        };
        caps
    }
}

fn v6(last: u8) -> IpAddress {
    IpAddress::Ipv6(Ipv6Address::from_bits(
        0xfe80_0000_0000_0000_0000_0000_0000_0000 | u128::from(last),
    ))
}

fn v4(last: u8) -> IpAddress {
    IpAddress::v4(10, 0, 0, last)
}

fn iface(device: &mut Pipe, last: u8) -> Interface {
    let hardware = match device.medium {
        Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last])),
        _ => HardwareAddress::Ip,
    };
    let mut config = Config::new(hardware);
    support::seed_sources(&mut config, u64::from(last));
    let mut iface = Interface::new(config, device, Instant::from_millis(0));
    iface.update_ip_addrs(|a| {
        a.push(IpCidr::new(v4(last), 24)).unwrap();
        a.push(IpCidr::new(v6(last), 64)).unwrap();
    });
    iface
}

fn pattern(conn: usize, dir: usize, at: usize) -> u8 {
    (at.wrapping_mul(31) ^ (at >> 8) ^ conn.wrapping_mul(7) ^ dir.wrapping_mul(101)) as u8
}

struct Stream {
    sent: usize,
    got: usize,
}

struct Conn {
    a: SocketHandle,
    b: SocketHandle,
    // 0: a -> b, 1: b -> a
    dir: [Stream; 2],
}

#[derive(Clone, Copy)]
struct Opts {
    medium: Medium,
    conns: usize,
    bytes: usize,
    refuse: u64,
    budget: u64,
    loss: u64,
    backwards: u64,
    udp: usize,
    rounds: usize,
    jump: u64,
    seed: u64,
}

struct World {
    a: Interface,
    b: Interface,
    da: Pipe,
    db: Pipe,
    sa: SocketSet<'static>,
    sb: SocketSet<'static>,
    now: i64,
    rng: Rng,
    loss: u64,
}

impl World {
    fn new(o: &Opts) -> Self {
        let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let n = Rc::new(RefCell::new(0));
        let mut da = Pipe {
            rx: x.clone(),
            tx: y.clone(),
            medium: o.medium,
            budget: usize::MAX,
            refuse: 0,
            rng: Rng(o.seed ^ 0x1234_5678_9abc),
            sent: n.clone(),
            refused: 0,
        };
        let mut db = Pipe {
            rx: y,
            tx: x,
            medium: o.medium,
            budget: usize::MAX,
            refuse: 0,
            rng: Rng(o.seed ^ 0x0fed_cba9_8765),
            sent: n,
            refused: 0,
        };
        let a = iface(&mut da, 1);
        let b = iface(&mut db, 2);
        World {
            a,
            b,
            da,
            db,
            sa: SocketSet::new(vec![]),
            sb: SocketSet::new(vec![]),
            now: 0,
            rng: Rng(o.seed | 1),
            loss: o.loss,
        }
    }

    fn in_flight(&self) -> bool {
        !self.da.rx.borrow().is_empty() || !self.db.rx.borrow().is_empty()
    }

    fn lose(&mut self) {
        if self.loss == 0 {
            return;
        }
        for q in [&self.da.rx, &self.db.rx] {
            let mut q = q.borrow_mut();
            let keep: VecDeque<Vec<u8>> = q
                .drain(..)
                .filter(|_| !(self.rng.below(1000) < self.loss))
                .collect();
            *q = keep;
        }
    }

    fn poll_both(&mut self, o: &Opts) {
        self.lose();
        for side in 0..2 {
            let mut t = self.now;
            if o.backwards > 0 && self.rng.chance(o.backwards) {
                t -= self.rng.below(200) as i64;
            }
            let budget = if o.budget == 0 {
                usize::MAX
            } else {
                1 + self.rng.below(o.budget) as usize
            };
            let ts = Instant::from_millis(t);
            if side == 0 {
                self.da.budget = budget;
                self.da.refuse = o.refuse;
                self.a.poll(ts, &mut self.da, &mut self.sa);
            } else {
                self.db.budget = budget;
                self.db.refuse = o.refuse;
                self.b.poll(ts, &mut self.db, &mut self.sb);
            }
        }
    }

    /// The next time to poll: soon while frames are on the link, else the
    /// earlier of the two interfaces' `poll_at`.
    fn next(&mut self) -> Option<i64> {
        if self.in_flight() {
            return Some(self.now + self.rng.below(3) as i64);
        }
        let now = Instant::from_millis(self.now);
        let pa = self.a.poll_at(now, &self.sa);
        let pb = self.b.poll_at(now, &self.sb);
        let at = match (pa, pb) {
            (Some(x), Some(y)) => Some(x.min(y)),
            (Some(x), None) | (None, Some(x)) => Some(x),
            (None, None) => None,
        }?;
        assert!(at >= now, "poll_at {at:?} before now {now:?}");
        Some(at.total_millis().max(self.now))
    }
}

fn run(o: Opts) {
    let mut w = World::new(&o);
    run_from(&mut w, &o);
}

fn run_from(w: &mut World, o: &Opts) {
    let o = *o;
    let setup_end = w.now + 5000;
    let mut rng = Rng(o.seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    // Duplicate address detection and neighbour discovery first.
    for _ in 0..3000 {
        w.poll_both(&o);
        match w.next() {
            Some(t) if t > w.now => w.now = t,
            Some(_) => w.now += 1,
            None => break,
        }
        if w.now > setup_end {
            break;
        }
    }
    for round in 0..o.rounds {
        let mut conns = Vec::new();
        for i in 0..o.conns {
            let port = 1000 + i as u16;
            let mut s = tcp::Socket::new(
                tcp::SocketBuffer::new(vec![0; 4096 + 1000 * (i % 5)]),
                tcp::SocketBuffer::new(vec![0; 4096 + 1500 * (i % 3)]),
            );
            s.listen(port).unwrap();
            let b = w.sb.add(s);
            let mut c = tcp::Socket::new(
                tcp::SocketBuffer::new(vec![0; 4096 + 700 * (i % 4)]),
                tcp::SocketBuffer::new(vec![0; 4096 + 1100 * (i % 6)]),
            );
            let remote = if i % 2 == 0 { v4(2) } else { v6(2) };
            c.connect(
                w.a.context(),
                (remote, port),
                20000 + (round * 64 + i) as u16,
            )
            .unwrap();
            let a = w.sa.add(c);
            conns.push(Conn {
                a,
                b,
                dir: [Stream { sent: 0, got: 0 }, Stream { sent: 0, got: 0 }],
            });
        }
        let meta = || vec![udp::PacketMetadata::EMPTY; 16];
        let mut udps = Vec::new();
        for i in 0..o.udp {
            let mut u1 = udp::Socket::new(
                udp::PacketBuffer::new(meta(), vec![0; 4096]),
                udp::PacketBuffer::new(meta(), vec![0; 4096]),
            );
            u1.bind(5000 + i as u16).unwrap();
            let mut u2 = udp::Socket::new(
                udp::PacketBuffer::new(meta(), vec![0; 4096]),
                udp::PacketBuffer::new(meta(), vec![0; 4096]),
            );
            u2.bind(6000 + i as u16).unwrap();
            udps.push((w.sa.add(u1), w.sb.add(u2), 0u32, 0u32));
        }
        w.da.refuse = o.refuse;
        w.db.refuse = o.refuse;
        let mut idle = 0;
        let mut last_progress = usize::MAX;
        let mut progress_at = 0i64;
        let mut steps = 0u64;
        let mut buf = vec![0u8; 8192];
        let start = w.now;
        loop {
            steps += 1;
            assert!(steps < 2_000_000, "no end: seed {}", o.seed);
            // Applications.
            for (ci, c) in conns.iter_mut().enumerate() {
                for dir in 0..2 {
                    let (src, sh, dst, dh) = if dir == 0 {
                        (&mut w.sa, c.a, &mut w.sb, c.b)
                    } else {
                        (&mut w.sb, c.b, &mut w.sa, c.a)
                    };
                    let st = &mut c.dir[dir];
                    {
                        let s = src.get_mut::<tcp::Socket<'_>>(sh);
                        if s.may_send() && st.sent < o.bytes {
                            let n = (1 + rng.below(3000) as usize).min(o.bytes - st.sent);
                            let data: Vec<u8> =
                                (0..n).map(|k| pattern(ci, dir, st.sent + k)).collect();
                            let put = s.send_slice(&data).unwrap();
                            st.sent += put;
                        }
                    }
                    let r = dst.get_mut::<tcp::Socket<'_>>(dh);
                    while r.can_recv() {
                        let want = 1 + rng.below(buf.len() as u64) as usize;
                        let n = r.recv_slice(&mut buf[..want]).unwrap();
                        for (k, &octet) in buf[..n].iter().enumerate() {
                            assert_eq!(
                                octet,
                                pattern(ci, dir, st.got + k),
                                "conn {ci} dir {dir} octet {} wrong (seed {})",
                                st.got + k,
                                o.seed
                            );
                        }
                        st.got += n;
                        assert!(st.got <= st.sent, "more arrived than was sent");
                    }
                }
            }
            for (i, u) in udps.iter_mut().enumerate() {
                if u.2 < 2000 && rng.chance(30) {
                    let s = w.sa.get_mut::<udp::Socket<'_>>(u.0);
                    let mut d = vec![0u8; 8 + rng.below(600) as usize];
                    d[..4].copy_from_slice(&u.2.to_be_bytes());
                    d[4..8].copy_from_slice(&(round as u32).to_be_bytes());
                    let to = if i % 2 == 0 { v4(2) } else { v6(2) };
                    if s.send_slice(&d, (to, 6000 + i as u16)).is_ok() {
                        u.2 += 1;
                    }
                }
                let r = w.sb.get_mut::<udp::Socket<'_>>(u.1);
                while let Ok((n, _)) = r.recv_slice(&mut buf) {
                    assert!(n >= 8);
                    let seq = u32::from_be_bytes(buf[..4].try_into().unwrap());
                    if u32::from_be_bytes(buf[4..8].try_into().unwrap()) != round as u32 {
                        continue;
                    }
                    assert!(
                        o.loss > 0 || seq == u.3,
                        "udp {i}: datagram {seq} where {} was due on a lossless link (seed {})",
                        u.3,
                        o.seed
                    );
                    assert!(
                        seq >= u.3,
                        "udp {i}: datagram {seq} after {} (dup or reorder)",
                        u.3
                    );
                    u.3 = seq + 1;
                }
            }
            let sent_before = *w.da.sent.borrow();
            w.poll_both(&o);
            let moved = *w.da.sent.borrow() != sent_before;
            let done = conns.iter().all(|c| c.dir.iter().all(|d| d.got == o.bytes));
            if done {
                break;
            }
            let progress: usize = conns
                .iter()
                .map(|c| c.dir[0].sent + c.dir[0].got + c.dir[1].sent + c.dir[1].got)
                .sum();
            if progress != last_progress {
                last_progress = progress;
                progress_at = w.now;
            }
            if w.now - progress_at > 600_000 {
                let states: Vec<_> = conns
                    .iter()
                    .map(|c| {
                        (
                            w.sa.get::<tcp::Socket<'_>>(c.a).state(),
                            w.sb.get::<tcp::Socket<'_>>(c.b).state(),
                            c.dir[0].sent,
                            c.dir[0].got,
                            c.dir[1].sent,
                            c.dir[1].got,
                        )
                    })
                    .collect();
                panic!(
                    "no progress for 600 s at {} (seed {}): {states:?}",
                    w.now, o.seed
                );
            }
            let readable = conns.iter().any(|c| {
                w.sa.get::<tcp::Socket<'_>>(c.a).can_recv()
                    || w.sb.get::<tcp::Socket<'_>>(c.b).can_recv()
            });
            if readable {
                // The applications read first; then the stack is asked.
                continue;
            }
            match w.next() {
                // Nothing owed below: the applications move next.
                None => {
                    if o.jump > 0 && rng.chance(o.jump) {
                        w.now += 3_600_000 * (1 + rng.below(10_000) as i64);
                        progress_at = w.now;
                    }
                    w.now += 1 + rng.below(5) as i64;
                }
                Some(t) if t > w.now => {
                    idle = 0;
                    w.now = t;
                }
                Some(_) => {
                    if moved || w.in_flight() {
                        idle = 0;
                    } else {
                        idle += 1;
                        assert!(
                            idle < 10_000,
                            "poll_at stays at now {} with nothing sent (seed {})",
                            w.now,
                            o.seed
                        );
                    }
                }
            }
            assert!(
                o.jump > 0 || w.now - start < 3_600_000,
                "an hour of simulated time without finishing (seed {})",
                o.seed
            );
        }

        // Both ends close; every connection reaches CLOSED or TIME-WAIT.
        for c in &conns {
            w.sa.get_mut::<tcp::Socket<'_>>(c.a).close();
            w.sb.get_mut::<tcp::Socket<'_>>(c.b).close();
        }
        let closing = w.now;
        loop {
            w.poll_both(&o);
            let shut = conns.iter().all(|c| {
                let a = w.sa.get::<tcp::Socket<'_>>(c.a).state();
                let b = w.sb.get::<tcp::Socket<'_>>(c.b).state();
                matches!(a, tcp::State::Closed | tcp::State::TimeWait)
                    && matches!(b, tcp::State::Closed | tcp::State::TimeWait)
            });
            let flushed = udps
                .iter()
                .all(|u| w.sa.get::<udp::Socket<'_>>(u.0).send_queue() == 0);
            if shut && flushed && !w.in_flight() {
                break;
            }
            let states: Vec<_> = conns
                .iter()
                .map(|c| {
                    (
                        w.sa.get::<tcp::Socket<'_>>(c.a).state(),
                        w.sb.get::<tcp::Socket<'_>>(c.b).state(),
                    )
                })
                .collect();
            assert!(
                w.now - closing < 600_000,
                "not closed after 600 s (seed {}, round {round}): {states:?}",
                o.seed
            );
            match w.next() {
                Some(t) if t > w.now => w.now = t,
                Some(_) => {}
                None => panic!(
                    "poll_at None while closing (seed {}, round {round}): {states:?}",
                    o.seed
                ),
            }
        }
        for c in conns {
            w.sa.remove(c.a);
            w.sb.remove(c.b);
        }
        for (i, u) in udps.iter_mut().enumerate() {
            let r = w.sb.get_mut::<udp::Socket<'_>>(u.1);
            while let Ok((n, _)) = r.recv_slice(&mut buf) {
                assert!(n >= 8);
                if u32::from_be_bytes(buf[4..8].try_into().unwrap()) == round as u32 {
                    u.3 = u32::from_be_bytes(buf[..4].try_into().unwrap()) + 1;
                }
            }
            assert!(
                o.loss > 0 || u.3 == u.2,
                "udp {i}: {} of {} datagrams arrived on a lossless link (seed {}, round {round}, {:?}, refuse {} budget {}): a queue {} in flight {}",
                u.3,
                u.2,
                o.seed,
                o.medium,
                o.refuse,
                o.budget,
                w.sa.get::<udp::Socket<'_>>(u.0).send_queue(),
                w.in_flight()
            );
        }
        for u in udps {
            w.sa.remove(u.0);
            w.sb.remove(u.1);
        }
    }
}

fn opts(seed: u64) -> Opts {
    Opts {
        medium: Medium::Ethernet,
        conns: 6,
        bytes: 60_000,
        refuse: 0,
        budget: 0,
        loss: 0,
        backwards: 0,
        udp: 2,
        rounds: 1,
        jump: 0,
        seed,
    }
}

#[test]
fn many_connections_over_a_clean_link() {
    for seed in 1..4 {
        run(opts(seed));
        run(Opts {
            medium: Medium::Ip,
            ..opts(seed)
        });
    }
}

#[test]
fn many_connections_when_the_device_refuses_tokens() {
    for seed in 1..6 {
        run(Opts {
            refuse: 20,
            budget: 4,
            ..opts(seed)
        });
        run(Opts {
            medium: Medium::Ip,
            refuse: 20,
            budget: 4,
            ..opts(seed)
        });
    }
}

#[test]
fn many_connections_over_a_lossy_link_with_time_going_backwards() {
    for seed in 1..6 {
        run(Opts {
            refuse: 10,
            budget: 6,
            loss: 20,
            backwards: 10,
            ..opts(seed)
        });
        run(Opts {
            medium: Medium::Ip,
            refuse: 10,
            budget: 6,
            loss: 20,
            backwards: 10,
            ..opts(seed)
        });
    }
}

#[test]
fn random_mixes() {
    let n: u64 = std::env::var("STRESS_SWEEP").map_or(60, |n| n.parse().unwrap());
    for seed in 1..=n {
        let mut r = Rng(seed * 7919 + 13);
        let o = Opts {
            medium: if r.chance(50) {
                Medium::Ethernet
            } else {
                Medium::Ip
            },
            conns: 1 + r.below(12) as usize,
            bytes: 1 + r.below(40_000) as usize,
            refuse: r.below(50),
            budget: r.below(8),
            loss: if r.chance(50) { r.below(60) } else { 0 },
            backwards: r.below(20),
            udp: r.below(4) as usize,
            rounds: 1 + r.below(4) as usize,
            jump: if r.chance(30) { r.below(30) } else { 0 },
            seed,
        };
        run(o);
    }
}

#[test]
fn traffic_at_the_end_of_time() {
    for medium in [Medium::Ethernet, Medium::Ip] {
        let o = Opts {
            medium,
            conns: 3,
            bytes: 20_000,
            ..opts(3)
        };
        let mut w = World::new(&o);
        // The clock jumps to near the largest instant, then traffic runs.
        w.now = i64::MAX / 1000 - 5_000_000;
        run_from(&mut w, &o);
    }
}

/// Two UDP sockets on one interface, the device taking `budget` frames a
/// poll: the first keeps its queue full, the second queues one datagram.
/// The polls until the second's datagram arrives.
fn udp_wait_behind_a_busy_udp_socket(medium: Medium, budget: usize) -> Option<usize> {
    let o = Opts { medium, ..opts(1) };
    let mut w = World::new(&o);
    for _ in 0..3000 {
        w.poll_both(&o);
        match w.next() {
            Some(t) if t > w.now => w.now = t,
            Some(_) => w.now += 1,
            None => break,
        }
        if w.now > 5000 {
            break;
        }
    }
    let meta = || vec![udp::PacketMetadata::EMPTY; 8];
    let socket = |port| {
        let mut u = udp::Socket::new(
            udp::PacketBuffer::new(meta(), vec![0; 4096]),
            udp::PacketBuffer::new(meta(), vec![0; 4096]),
        );
        u.bind(port).unwrap();
        u
    };
    let busy = w.sa.add(socket(5000));
    let quiet = w.sa.add(socket(5001));
    let sink = w.sb.add(socket(6000));
    let to = (v4(2), 6000);
    // The peer's address resolved first.
    w.sa.get_mut::<udp::Socket<'_>>(busy)
        .send_slice(&[0; 8], to)
        .unwrap();
    for _ in 0..20 {
        w.now += 1;
        w.poll_both(&o);
    }
    let mut buf = [0u8; 64];
    while w
        .sb
        .get_mut::<udp::Socket<'_>>(sink)
        .recv_slice(&mut buf)
        .is_ok()
    {}
    w.sa.get_mut::<udp::Socket<'_>>(quiet)
        .send_slice(&[1; 8], to)
        .unwrap();
    for polls in 1..2000 {
        let s = w.sa.get_mut::<udp::Socket<'_>>(busy);
        while s.send_slice(&[0; 8], to).is_ok() {}
        w.now += 1;
        w.da.budget = budget;
        w.a.poll(Instant::from_millis(w.now), &mut w.da, &mut w.sa);
        w.db.budget = usize::MAX;
        w.b.poll(Instant::from_millis(w.now), &mut w.db, &mut w.sb);
        while let Ok((n, _)) = w.sb.get_mut::<udp::Socket<'_>>(sink).recv_slice(&mut buf) {
            if buf[..n] == [1; 8] {
                return Some(polls);
            }
        }
    }
    None
}

#[test]
fn a_busy_udp_socket_does_not_hold_up_another() {
    for medium in [Medium::Ethernet, Medium::Ip] {
        for budget in [1, 2] {
            let waited = udp_wait_behind_a_busy_udp_socket(medium, budget);
            assert!(
                waited.is_some_and(|p| p <= 2),
                "{medium:?}, {budget} frames a poll: the quiet socket's datagram waited {waited:?} polls"
            );
        }
    }
}

/// A device that takes `budget` frames a poll; a bulk TCP sender on the
/// same interface as a UDP socket with one datagram queued.
fn udp_wait_behind_bulk_tcp(medium: Medium, budget: usize) -> (i64, usize) {
    let o = Opts { medium, ..opts(1) };
    let mut w = World::new(&o);
    for _ in 0..3000 {
        w.poll_both(&o);
        match w.next() {
            Some(t) if t > w.now => w.now = t,
            Some(_) => w.now += 1,
            None => break,
        }
        if w.now > 5000 {
            break;
        }
    }
    let mut s = tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 1 << 20]),
        tcp::SocketBuffer::new(vec![0; 1 << 20]),
    );
    s.listen(80).unwrap();
    let b = w.sb.add(s);
    let mut c = tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 1 << 20]),
        tcp::SocketBuffer::new(vec![0; 1 << 20]),
    );
    c.connect(w.a.context(), (v4(2), 80), 20000).unwrap();
    let a = w.sa.add(c);
    let meta = || vec![udp::PacketMetadata::EMPTY; 4];
    let mut u = udp::Socket::new(
        udp::PacketBuffer::new(meta(), vec![0; 2048]),
        udp::PacketBuffer::new(meta(), vec![0; 2048]),
    );
    u.bind(5000).unwrap();
    let ua = w.sa.add(u);
    let mut u = udp::Socket::new(
        udp::PacketBuffer::new(meta(), vec![0; 2048]),
        udp::PacketBuffer::new(meta(), vec![0; 2048]),
    );
    u.bind(6000).unwrap();
    let ub = w.sb.add(u);
    for _ in 0..50 {
        w.now += 1;
        w.poll_both(&o);
    }
    assert_eq!(
        w.sa.get::<tcp::Socket<'_>>(a).state(),
        tcp::State::Established
    );
    let data = vec![7u8; 1 << 20];
    let mut buf = vec![0u8; 1 << 20];
    w.sa.get_mut::<tcp::Socket<'_>>(a)
        .send_slice(&data)
        .unwrap();
    // A few polls so the bulk transfer is under way.
    for _ in 0..20 {
        w.now += 1;
        w.da.budget = budget;
        w.a.poll(Instant::from_millis(w.now), &mut w.da, &mut w.sa);
        w.db.budget = usize::MAX;
        w.b.poll(Instant::from_millis(w.now), &mut w.db, &mut w.sb);
        let _ = w.sb.get_mut::<tcp::Socket<'_>>(b).recv_slice(&mut buf);
    }
    w.sa.get_mut::<udp::Socket<'_>>(ua)
        .send_slice(&[1; 32], (v4(2), 6000))
        .unwrap();
    let asked = w.now;
    let mut polls = 0;
    loop {
        w.now += 1;
        polls += 1;
        w.da.budget = budget;
        w.a.poll(Instant::from_millis(w.now), &mut w.da, &mut w.sa);
        w.db.budget = usize::MAX;
        w.b.poll(Instant::from_millis(w.now), &mut w.db, &mut w.sb);
        let _ = w.sb.get_mut::<tcp::Socket<'_>>(b).recv_slice(&mut buf);
        if w.sb
            .get_mut::<udp::Socket<'_>>(ub)
            .recv_slice(&mut buf)
            .is_ok()
        {
            let left = w.sa.get::<tcp::Socket<'_>>(a).send_queue();
            return (w.now - asked, left);
        }
        assert!(polls < 1_000_000);
    }
}

#[test]
fn a_udp_datagram_is_not_held_behind_a_bulk_tcp_transfer() {
    for medium in [Medium::Ethernet, Medium::Ip] {
        for budget in [1, 2, 4] {
            let (waited, left) = udp_wait_behind_bulk_tcp(medium, budget);
            assert!(
                waited <= 2,
                "{medium:?}, {budget} frames a poll: the datagram waited {waited} polls behind the bulk transfer ({left} octets still queued when it went)"
            );
        }
    }
}

#[test]
fn a_connect_to_a_neighbour_that_never_answers_times_out() {
    for remote in [IpAddress::v4(10, 0, 0, 9), v6(9)] {
        let o = Opts { ..opts(1) };
        let mut w = World::new(&o);
        for _ in 0..3000 {
            w.poll_both(&o);
            match w.next() {
                Some(t) if t > w.now => w.now = t,
                Some(_) => w.now += 1,
                None => break,
            }
            if w.now > 5000 {
                break;
            }
        }
        let mut c = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0; 4096]),
            tcp::SocketBuffer::new(vec![0; 4096]),
        );
        c.connect(w.a.context(), (remote, 80), 20000).unwrap();
        let h = w.sa.add(c);
        let start = w.now;
        let mut wakes = Vec::new();
        while w.now - start < 600_000 {
            w.a.poll(Instant::from_millis(w.now), &mut w.da, &mut w.sa);
            w.da.rx.borrow_mut().clear();
            w.db.rx.borrow_mut().clear();
            match w.a.poll_at(Instant::from_millis(w.now), &w.sa) {
                Some(t) if t.total_millis() > w.now => {
                    wakes.push(t.total_millis() - start);
                    w.now = t.total_millis().min(start + 600_000);
                }
                Some(_) => w.now += 1,
                None => break,
            }
        }
        let state = w.sa.get::<tcp::Socket<'_>>(h).state();
        assert_eq!(
            state,
            tcp::State::Closed,
            "{remote}: still {state:?} 600 s after connect; poll_at wakes (ms after connect): {:?}",
            &wakes[..wakes.len().min(20)]
        );
    }
}

#[test]
fn an_ipv4_directed_broadcast_uses_the_ethernet_broadcast_address() {
    let mut w = World::new(&opts(1));
    let mut socket = udp::Socket::new(
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 2], vec![0; 128]),
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 2], vec![0; 128]),
    );
    socket.bind(5000).unwrap();
    socket.send_slice(b"broadcast", (v4(255), 6000)).unwrap();
    w.sa.add(socket);
    w.a.poll(Instant::from_millis(0), &mut w.da, &mut w.sa);

    let frames = w.db.rx.borrow();
    let datagram = frames
        .iter()
        .find(|frame| frame[12..14] == [0x08, 0x00])
        .expect("broadcast datagram goes out without address resolution");
    assert_eq!(&datagram[..6], &[0xff; 6]);
    assert_eq!(&datagram[30..34], &[10, 0, 0, 255]);
    assert!(frames.iter().all(|frame| frame[12..14] != [0x08, 0x06]));
}

#[test]
fn a_udp_datagram_to_a_silent_neighbour_does_not_hold_up_the_next() {
    for (dead, live) in [(IpAddress::v4(10, 0, 0, 9), v4(2)), (v6(9), v6(2))] {
        let o = Opts { ..opts(1) };
        let mut w = World::new(&o);
        for _ in 0..3000 {
            w.poll_both(&o);
            match w.next() {
                Some(t) if t > w.now => w.now = t,
                Some(_) => w.now += 1,
                None => break,
            }
            if w.now > 5000 {
                break;
            }
        }
        let meta = || vec![udp::PacketMetadata::EMPTY; 4];
        let mut u = udp::Socket::new(
            udp::PacketBuffer::new(meta(), vec![0; 2048]),
            udp::PacketBuffer::new(meta(), vec![0; 2048]),
        );
        u.bind(5000).unwrap();
        let ua = w.sa.add(u);
        let mut u = udp::Socket::new(
            udp::PacketBuffer::new(meta(), vec![0; 2048]),
            udp::PacketBuffer::new(meta(), vec![0; 2048]),
        );
        u.bind(6000).unwrap();
        let ub = w.sb.add(u);
        let s = w.sa.get_mut::<udp::Socket<'_>>(ua);
        s.send_slice(&[1; 16], (dead, 6000)).unwrap();
        s.send_slice(&[2; 16], (live, 6000)).unwrap();
        let start = w.now;
        let mut got = false;
        let mut wakes = Vec::new();
        while w.now - start < 600_000 {
            w.poll_both(&o);
            let mut buf = [0u8; 64];
            if let Ok((n, _)) = w.sb.get_mut::<udp::Socket<'_>>(ub).recv_slice(&mut buf) {
                assert_eq!(&buf[..n], &[2; 16]);
                got = true;
                break;
            }
            match w.next() {
                Some(t) if t > w.now => {
                    wakes.push(t - start);
                    w.now = t.min(start + 600_000);
                }
                Some(_) => w.now += 1,
                None => break,
            }
        }
        assert!(
            got,
            "{dead}: the datagram to {live} never went; wakes {:?}, queue {}",
            &wakes[..wakes.len().min(10)],
            w.sa.get::<udp::Socket<'_>>(ua).send_queue()
        );
        eprintln!("{dead}: next datagram arrived after {} ms", w.now - start);
    }
}
