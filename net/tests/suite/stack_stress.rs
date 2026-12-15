//! Two interfaces on one in-memory link under a device that refuses
//! transmit tokens at random, with many TCP connections over IPv4 and IPv6
//! and UDP sockets at once: every byte sent arrives once and in order,
//! every UDP datagram at most once and in order, `poll_at` is never later
//! than the work owed and never asks for a poll forever with nothing to do.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::{Interface, OwnedSocketSet, SocketConfig, TcpHandle, UdpHandle};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp;
use fictionet_net::time::Instant;
use fictionet_net::wire::{
    EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint, Ipv6Address,
};

use super::memory::{owned, sized, tcp_buffers};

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
    frame: Vec<u8>,
}

impl Device for Pipe {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.frame = self.rx.borrow_mut().pop_front()?;
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        if self.budget == 0 || self.rng.chance(self.refuse) {
            self.refused += 1;
            return None;
        }
        self.budget -= 1;
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        let packet = core::mem::take(&mut self.frame);
        *self.sent.borrow_mut() += 1;
        self.tx.borrow_mut().push_back(packet);
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: self.medium,
            max_transmission_unit: match self.medium {
                Medium::Ethernet => 1514,
                _ => 1500,
            },
            ..DeviceCapabilities::default()
        }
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
    let config = super::config_of(hardware, u64::from(last));
    let mut iface = Interface::new(config, device, Instant::from_millis(0)).unwrap();
    iface
        .update_ip_addrs(|a| {
            a.push(IpCidr::new(v4(last), 24).unwrap()).unwrap();
            a.push(IpCidr::new(v6(last), 64).unwrap()).unwrap();
        })
        .unwrap();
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
    a: TcpHandle,
    b: TcpHandle,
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
    sa: OwnedSocketSet,
    sb: OwnedSocketSet,
    now: i64,
    rng: Rng,
    loss: u64,
}

/// The limits of the stress runs: `o.conns` connections and `o.udp` UDP
/// sockets of queues of 16 datagrams and 4096 octets. A set's connections
/// share one buffer size, so the sizes vary with the seed: A's receive
/// buffers are 4096 + 700 * (seed % 4) octets and its send buffers 4096 +
/// 1100 * (seed % 6); B's 4096 + 1000 * (seed % 5) and 4096 + 1500 * (seed
/// % 3).
fn stress_limits(o: &Opts) -> (SocketConfig, SocketConfig) {
    let k = o.seed as usize;
    let base = |id| sized(id, o.conns, 4096, o.udp, 16, 4096);
    (
        tcp_buffers(base(1), 4096 + 700 * (k % 4), 4096 + 1100 * (k % 6)),
        tcp_buffers(base(2), 4096 + 1000 * (k % 5), 4096 + 1500 * (k % 3)),
    )
}

impl World {
    fn new(o: &Opts) -> Self {
        let (ca, cb) = stress_limits(o);
        Self::with(o, &ca, &cb)
    }

    /// A world whose A takes the limits `ca` and B `cb`.
    fn with(o: &Opts, ca: &SocketConfig, cb: &SocketConfig) -> Self {
        let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let n = Rc::new(RefCell::new(0));
        let mut da = Pipe {
            frame: Vec::new(),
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
            frame: Vec::new(),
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
        let (sa, sb) = (owned(ca, &a), owned(cb, &b));
        World {
            a,
            b,
            da,
            db,
            sa,
            sb,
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
            let b = w.sb.add_tcp().unwrap();
            w.sb.tcp_mut().listen(b, port.into()).unwrap();
            let remote = if i % 2 == 0 { v4(2) } else { v6(2) };
            let a = w.sa.add_tcp().unwrap();
            let local = 20000 + (round * 64 + i) as u16;
            w.sa.tcp_mut()
                .connect(
                    a,
                    w.a.context(),
                    IpEndpoint::new(remote, port).into(),
                    local.into(),
                )
                .unwrap();
            conns.push(Conn {
                a,
                b,
                dir: [Stream { sent: 0, got: 0 }, Stream { sent: 0, got: 0 }],
            });
        }
        let mut udps: Vec<(UdpHandle, UdpHandle, u32, u32)> = Vec::new();
        for i in 0..o.udp {
            let u1 = w.sa.add_udp().unwrap();
            w.sa.udp_mut().bind(u1, (5000 + i as u16).into()).unwrap();
            let u2 = w.sb.add_udp().unwrap();
            w.sb.udp_mut().bind(u2, (6000 + i as u16).into()).unwrap();
            udps.push((u1, u2, 0u32, 0u32));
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
                        let s = src.tcp_mut();
                        if s.status(sh).unwrap().may_send && st.sent < o.bytes {
                            let n = (1 + rng.below(3000) as usize).min(o.bytes - st.sent);
                            let data: Vec<u8> =
                                (0..n).map(|k| pattern(ci, dir, st.sent + k)).collect();
                            let put = s.send_slice(sh, &data).unwrap();
                            st.sent += put;
                        }
                    }
                    let r = dst.tcp_mut();
                    while r.status(dh).unwrap().can_recv {
                        let want = 1 + rng.below(buf.len() as u64) as usize;
                        let n = r.recv_slice(dh, &mut buf[..want]).unwrap();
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
                    let s = w.sa.udp_mut();
                    let mut d = vec![0u8; 8 + rng.below(600) as usize];
                    d[..4].copy_from_slice(&u.2.to_be_bytes());
                    d[4..8].copy_from_slice(&(round as u32).to_be_bytes());
                    let to = if i % 2 == 0 { v4(2) } else { v6(2) };
                    let to = IpEndpoint::new(to, 6000 + i as u16).into();
                    if s.send_slice(u.0, &d, &to).is_ok() {
                        u.2 += 1;
                    }
                }
                let r = w.sb.udp_mut();
                while let Ok((n, _)) = r.recv_slice(u.1, &mut buf) {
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
                            w.sa.tcp().status(c.a).unwrap().state,
                            w.sb.tcp().status(c.b).unwrap().state,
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
                w.sa.tcp().status(c.a).unwrap().can_recv || w.sb.tcp().status(c.b).unwrap().can_recv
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
            w.sa.tcp_mut().close(c.a).unwrap();
            w.sb.tcp_mut().close(c.b).unwrap();
        }
        let closing = w.now;
        loop {
            w.poll_both(&o);
            let shut = conns.iter().all(|c| {
                let a = w.sa.tcp().status(c.a).unwrap().state;
                let b = w.sb.tcp().status(c.b).unwrap().state;
                matches!(a, tcp::State::Closed | tcp::State::TimeWait)
                    && matches!(b, tcp::State::Closed | tcp::State::TimeWait)
            });
            let flushed = udps
                .iter()
                .all(|u| w.sa.udp().status(u.0).unwrap().send_queue == 0);
            if shut && flushed && !w.in_flight() {
                break;
            }
            let states: Vec<_> = conns
                .iter()
                .map(|c| {
                    (
                        w.sa.tcp().status(c.a).unwrap().state,
                        w.sb.tcp().status(c.b).unwrap().state,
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
            w.sa.remove_tcp(c.a).unwrap();
            w.sb.remove_tcp(c.b).unwrap();
        }
        for (i, u) in udps.iter_mut().enumerate() {
            let r = w.sb.udp_mut();
            while let Ok((n, _)) = r.recv_slice(u.1, &mut buf) {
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
                w.sa.udp().status(u.0).unwrap().send_queue,
                w.in_flight()
            );
        }
        for u in udps {
            w.sa.remove_udp(u.0).unwrap();
            w.sb.remove_udp(u.1).unwrap();
        }
    }
}

/// The least octets a UDP queue may hold.
const MIN: usize = fictionet_layer_udp::MIN_RECEIVE_BUFFER;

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
    // UDP sockets of queues of 8 datagrams and 4096 octets: two at A, one
    // at B.
    let mut w = World::with(
        &o,
        &sized(1, 0, 4096, 2, 8, 4096),
        &sized(2, 0, 4096, 1, 8, 4096),
    );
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
    let socket = |set: &mut OwnedSocketSet, port: u16| {
        let u = set.add_udp().unwrap();
        set.udp_mut().bind(u, port.into()).unwrap();
        u
    };
    let busy = socket(&mut w.sa, 5000);
    let quiet = socket(&mut w.sa, 5001);
    let sink = socket(&mut w.sb, 6000);
    let to = (v4(2), 6000);
    // The peer's address resolved first.
    w.sa.udp_mut()
        .send_slice(busy, &[0; 8], &IpEndpoint::from(to).into())
        .unwrap();
    for _ in 0..20 {
        w.now += 1;
        w.poll_both(&o);
    }
    let mut buf = [0u8; 64];
    while w.sb.udp_mut().recv_slice(sink, &mut buf).is_ok() {}
    w.sa.udp_mut()
        .send_slice(quiet, &[1; 8], &IpEndpoint::from(to).into())
        .unwrap();
    for polls in 1..2000 {
        let s = w.sa.udp_mut();
        while s
            .send_slice(busy, &[0; 8], &IpEndpoint::from(to).into())
            .is_ok()
        {}
        w.now += 1;
        w.da.budget = budget;
        w.a.poll(Instant::from_millis(w.now), &mut w.da, &mut w.sa);
        w.db.budget = usize::MAX;
        w.b.poll(Instant::from_millis(w.now), &mut w.db, &mut w.sb);
        while let Ok((n, _)) = w.sb.udp_mut().recv_slice(sink, &mut buf) {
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
    // A TCP connection of 1 MiB buffers and a UDP socket of queues of 4
    // datagrams and 2048 octets at each end.
    let mut w = World::with(
        &o,
        &sized(1, 1, 1 << 20, 1, 4, 2048),
        &sized(2, 1, 1 << 20, 1, 4, 2048),
    );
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
    let b = w.sb.add_tcp().unwrap();
    w.sb.tcp_mut().listen(b, 80.into()).unwrap();
    let a = w.sa.add_tcp().unwrap();
    w.sa.tcp_mut()
        .connect(
            a,
            w.a.context(),
            IpEndpoint::new(v4(2), 80).into(),
            20000.into(),
        )
        .unwrap();
    let ua = w.sa.add_udp().unwrap();
    w.sa.udp_mut().bind(ua, 5000.into()).unwrap();
    let ub = w.sb.add_udp().unwrap();
    w.sb.udp_mut().bind(ub, 6000.into()).unwrap();
    for _ in 0..50 {
        w.now += 1;
        w.poll_both(&o);
    }
    assert_eq!(w.sa.tcp().status(a).unwrap().state, tcp::State::Established);
    let data = vec![7u8; 1 << 20];
    let mut buf = vec![0u8; 1 << 20];
    w.sa.tcp_mut().send_slice(a, &data).unwrap();
    // A few polls so the bulk transfer is under way.
    for _ in 0..20 {
        w.now += 1;
        w.da.budget = budget;
        w.a.poll(Instant::from_millis(w.now), &mut w.da, &mut w.sa);
        w.db.budget = usize::MAX;
        w.b.poll(Instant::from_millis(w.now), &mut w.db, &mut w.sb);
        let _ = w.sb.tcp_mut().recv_slice(b, &mut buf);
    }
    w.sa.udp_mut()
        .send_slice(ua, &[1; 32], &IpEndpoint::from((v4(2), 6000)).into())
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
        let _ = w.sb.tcp_mut().recv_slice(b, &mut buf);
        if w.sb.udp_mut().recv_slice(ub, &mut buf).is_ok() {
            let left = w.sa.tcp().status(a).unwrap().send_queue;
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
        // A TCP connection of 4096-octet buffers.
        let limits = |id| sized(id, 1, 4096, 0, 1, MIN);
        let mut w = World::with(&o, &limits(1), &limits(2));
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
        let h = w.sa.add_tcp().unwrap();
        w.sa.tcp_mut()
            .connect(
                h,
                w.a.context(),
                IpEndpoint::new(remote, 80).into(),
                20000.into(),
            )
            .unwrap();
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
        let state = w.sa.tcp().status(h).unwrap().state;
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
    // A UDP socket of queues of 2 datagrams and the least octets a UDP
    // queue may hold.
    let limits = |id| sized(id, 0, 128, 1, 2, MIN);
    let mut w = World::with(&opts(1), &limits(1), &limits(2));
    let socket = w.sa.add_udp().unwrap();
    w.sa.udp_mut().bind(socket, 5000.into()).unwrap();
    w.sa.udp_mut()
        .send_slice(socket, b"broadcast", &IpEndpoint::new(v4(255), 6000).into())
        .unwrap();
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
        // A UDP socket of queues of 4 datagrams and 2048 octets.
        let limits = |id| sized(id, 0, 4096, 1, 4, 2048);
        let mut w = World::with(&o, &limits(1), &limits(2));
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
        let ua = w.sa.add_udp().unwrap();
        w.sa.udp_mut().bind(ua, 5000.into()).unwrap();
        let ub = w.sb.add_udp().unwrap();
        w.sb.udp_mut().bind(ub, 6000.into()).unwrap();
        let s = w.sa.udp_mut();
        s.send_slice(ua, &[1; 16], &IpEndpoint::new(dead, 6000).into())
            .unwrap();
        s.send_slice(ua, &[2; 16], &IpEndpoint::new(live, 6000).into())
            .unwrap();
        let start = w.now;
        let mut got = false;
        let mut wakes = Vec::new();
        while w.now - start < 600_000 {
            w.poll_both(&o);
            let mut buf = [0u8; 64];
            if let Ok((n, _)) = w.sb.udp_mut().recv_slice(ub, &mut buf) {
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
            w.sa.udp().status(ua).unwrap().send_queue
        );
        eprintln!("{dead}: next datagram arrived after {} ms", w.now - start);
    }
}
