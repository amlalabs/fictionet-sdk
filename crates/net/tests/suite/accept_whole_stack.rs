//! The native run beside `StackAccept.ProgramMeetsRfc`, through public calls alone: after
//! a poll that sends, on a device that always has room, nothing that may go is left, and a call
//! is refused only for a reason the statement names. Two hosts live random lives over a link
//! that loses nothing. What went out is read from the frames.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::{BTreeMap, VecDeque};
use std::rc::Rc;

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::PollResult;
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv6Address};
use fictionet_net::error::{SendError, UdpSendError};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet, TcpListener, TcpStream, UdpMetadata, UdpSocket};

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(ROOM).send_bytes(ROOM);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(4096);

const ROOM: usize = 2048;
const ROWS: usize = 6;

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d) % n
    }
}

type Queue = Rc<RefCell<VecDeque<Vec<u8>>>>;

struct Link {
    medium: Medium,
    rx: Queue,
    tx: Queue,
    frame: Vec<u8>,
}

impl Device for Link {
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
        self.tx
            .borrow_mut()
            .push_back(core::mem::take(&mut self.frame));
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: self.medium,
            max_transmission_unit: 1514,
            ..DeviceCapabilities::default()
        }
    }
}

const fn ip(last: u8) -> Address {
    Address::V4([10, 0, 0, last])
}

/// One end of a connection, by the frames it sent and read.
#[derive(Default)]
struct Wire {
    iss: Option<u32>,
    nxt: u32,
    una: u32,
    fin: bool,
    reset: bool,
    /// The peer's window, its shift, the largest it had, and its MSS.
    window: u32,
    shift: u32,
    most: u32,
    mss: u32,
    peer: bool,
    /// Octets the program was told were taken.
    written: u32,
    closed: bool,
    dialled: bool,
}

struct Tcp {
    to: u8,
    ports: (u16, u16),
    seq: u32,
    ack: u32,
    flags: u8,
    window: u32,
    len: u32,
    mss: Option<u32>,
    shift: Option<u32>,
}

fn be(b: &[u8], at: usize, n: usize) -> u32 {
    b[at..at + n]
        .iter()
        .fold(0, |v, x| (v << 8) | u32::from(*x))
}

fn packet(medium: Medium, frame: &[u8]) -> Option<&[u8]> {
    match medium {
        Medium::Ethernet => (be(frame, 12, 2) == 0x0800).then(|| &frame[14..]),
        _ => Some(frame),
    }
}

fn tcp(medium: Medium, frame: &[u8]) -> Option<Tcp> {
    let p = packet(medium, frame)?;
    if p[0] != 0x45 || p[9] != 6 {
        return None;
    }
    let s = &p[20..be(p, 2, 2) as usize];
    let header = usize::from(s[12] >> 4) * 4;
    let (mut mss, mut shift, mut at) = (None, None, 20);
    while at < header && s[at] != 0 {
        if s[at] == 1 {
            at += 1;
            continue;
        }
        match s[at] {
            2 => mss = Some(be(s, at + 2, 2)),
            3 => shift = Some(u32::from(s[at + 2])),
            _ => {}
        }
        at += usize::from(s[at + 1]);
    }
    Some(Tcp {
        to: p[19],
        ports: (be(s, 0, 2) as u16, be(s, 2, 2) as u16),
        seq: be(s, 4, 4),
        ack: be(s, 8, 4),
        flags: s[13],
        window: be(s, 14, 2),
        len: (s.len() - header) as u32,
        mss,
        shift,
    })
}

struct Host {
    link: Link,
    net: OwnedNet,
    listener: Option<TcpListener>,
    streams: Vec<(TcpStream, (u16, u16))>,
    udp: UdpSocket,
    wires: BTreeMap<(u16, u16), Wire>,
    /// Datagrams taken and not seen on the wire: destination, mark and length.
    datagrams: Vec<(u8, u32, usize)>,
    /// Hosts whose link address was asked for, and those that answered.
    asked: Vec<u8>,
    answered: Vec<u8>,
    /// Octets of the datagrams that wait to be read, after the last poll.
    unread: usize,
    /// Connections given up whose rows may still be in use.
    left: usize,
}

fn host(medium: Medium, last: u8) -> Host {
    let mut link = Link {
        medium,
        rx: Queue::default(),
        tx: Queue::default(),
        frame: Vec::new(),
    };
    let hardware = match medium {
        Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last])),
        _ => HardwareAddress::Ip,
    };
    let mut net = Net::builder(hardware, super::secrets_of(u64::from(last), last))
        .tcp_capacity(ROWS)
        .udp_capacity(1)
        .build(&mut link, Instant::from_millis(0))
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(ip(last), 24).unwrap()])
        .unwrap();
    let listener = (last == 2).then(|| net.listen(80, 1, TCP, TcpOptions::new()).unwrap());
    let udp = net.bind_udp(53, UDP, UdpOptions::new()).unwrap();
    Host {
        link,
        net,
        listener,
        streams: Vec::new(),
        udp,
        wires: BTreeMap::new(),
        datagrams: Vec::new(),
        asked: Vec::new(),
        answered: Vec::new(),
        unread: 0,
        left: 0,
    }
}

/// What was reached, and each kind of fault with how often it came and where first.
#[derive(Default, Debug)]
struct Seen {
    arms: BTreeMap<&'static str, u64>,
    faults: BTreeMap<&'static str, (u64, String)>,
}

impl Seen {
    fn hit(&mut self, arm: &'static str) {
        *self.arms.entry(arm).or_default() += 1;
    }

    fn check(&mut self, holds: bool, fault: &'static str, at: &str, more: impl FnOnce() -> String) {
        if !holds {
            self.faults
                .entry(fault)
                .or_insert_with(|| (0, format!("{at}: {}", more())))
                .0 += 1;
        }
    }
}

fn before(a: u32, b: u32) -> bool {
    (b.wrapping_sub(a) as i32) > 0
}

impl Host {
    /// Polls, and reads both ways of the device. Then nothing that may go is left.
    fn poll(&mut self, now: Instant, seen: &mut Seen, at: &str) {
        let medium = self.link.medium;
        let read: Vec<_> = self.link.rx.borrow().iter().cloned().collect();
        let skip = self.link.tx.borrow().len();
        let told = self.net.poll(now, &mut self.link);
        assert!(self.link.rx.borrow().is_empty(), "{at}: frames left unread");
        let wrote: Vec<_> = self.link.tx.borrow().iter().skip(skip).cloned().collect();
        let error = self.net.udp_mut(&self.udp).take_error().unwrap();
        if told == PollResult::None {
            if !wrote.is_empty() {
                seen.hit("poll said no socket changed and sent");
            }
            seen.hit("poll said no socket changed");
            seen.check(error.is_none(), "poll said None with an error", at, || {
                format!("{error:?}")
            });
            let segments = read.iter().filter(|f| tcp(medium, f).is_some()).count();
            seen.check(
                segments == 0,
                "poll said None and took a segment",
                at,
                || format!("{segments}"),
            );
            let datagrams = self.net.udp(&self.udp).status().unwrap().recv_queue;
            seen.check(
                datagrams == self.unread,
                "poll said None and a datagram came",
                at,
                || format!("{datagrams} octets, {} before", self.unread),
            );
        }
        let mut syns = Vec::new();
        for frame in &read {
            if medium == Medium::Ethernet && be(frame, 12, 2) == 0x0806 {
                if be(frame, 20, 2) == 2 {
                    self.answered.push(frame[31]);
                } else if frame[41] == self.wires_owner() {
                    seen.hit("ARP reply");
                    seen.check(
                        wrote.iter().any(|w| {
                            be(w, 12, 2) == 0x0806 && be(w, 20, 2) == 2 && w[41] == frame[31]
                        }),
                        "ARP request without a reply",
                        at,
                        String::new,
                    );
                }
            }
            if let Some(s) = tcp(medium, frame) {
                let w = self.wires.entry((s.ports.1, s.ports.0)).or_default();
                if s.flags & 2 != 0 {
                    w.peer = true;
                    w.mss = s.mss.unwrap_or(536);
                    w.shift = s.shift.unwrap_or(0);
                    if s.flags & 16 == 0 {
                        syns.push((s.ports.1, s.ports.0));
                    }
                }
                if s.flags & 4 != 0 {
                    w.reset = true;
                }
                if s.flags & 16 != 0 && w.iss.is_some() && !before(s.ack, w.una) {
                    w.una = s.ack;
                    w.window = if s.flags & 2 != 0 {
                        s.window
                    } else {
                        s.window << w.shift
                    };
                    w.most = w.most.max(w.window);
                }
            }
        }
        self.unread = self.net.udp(&self.udp).status().unwrap().recv_queue;
        let earlier = self.asked.len();
        for frame in &wrote {
            if medium == Medium::Ethernet && be(frame, 12, 2) == 0x0806 && be(frame, 20, 2) == 1 {
                self.asked.push(frame[41]);
            }
            if let Some(p) = packet(medium, frame)
                && p[9] == 17
            {
                let mark = be(p, 28, 4);
                let i = self
                    .datagrams
                    .iter()
                    .position(|d| (d.0, d.1) == (p[19], mark))
                    .unwrap_or_else(|| panic!("{at}: a datagram went that was not taken"));
                self.datagrams.remove(i);
                seen.hit("datagram");
            }
            if let Some(s) = tcp(medium, frame) {
                assert_eq!(s.to, 3 - self.wires_owner());
                let w = self.wires.entry(s.ports).or_default();
                if s.flags & 2 != 0 {
                    if w.iss.is_none() {
                        w.iss = Some(s.seq);
                        w.una = s.seq;
                    }
                    w.nxt = s.seq.wrapping_add(1);
                    seen.hit(if s.flags & 16 != 0 { "SYN+ACK" } else { "SYN" });
                } else if s.flags & 4 != 0 {
                    w.reset = true;
                    seen.hit("reset");
                } else {
                    let end = s
                        .seq
                        .wrapping_add(s.len)
                        .wrapping_add(u32::from(s.flags & 1));
                    if before(w.nxt, end) {
                        w.nxt = end;
                    }
                    if s.len > 0 {
                        seen.hit("data");
                    }
                    if s.flags & 1 != 0 {
                        w.fin = true;
                        seen.hit("FIN");
                    }
                }
            }
        }
        // The first of the queue ends without a frame when nobody answers for its address.
        let queued = self.net.udp(&self.udp).status().unwrap().send_queue;
        let left = |d: &[(u8, u32, usize)]| d.iter().map(|d| d.2).sum::<usize>();
        if left(&self.datagrams) != queued {
            seen.hit("nobody answered");
            let since = self.asked.split_off(earlier);
            self.asked.retain(|a| *a != 77);
            self.asked.extend(since);
            seen.check(
                error.is_some(),
                "a datagram ended in silence",
                at,
                String::new,
            );
            while left(&self.datagrams) > queued {
                let first = self.datagrams.remove(0);
                seen.check(first.0 == 77, "a datagram was dropped", at, || {
                    format!("to {}", first.0)
                });
            }
            assert_eq!(left(&self.datagrams), queued, "{at}");
        }
        let other = 3 - self.wires_owner();
        let waits = |to: u8| {
            medium == Medium::Ethernet && self.asked.contains(&to) && !self.answered.contains(&to)
        };
        // The datagrams of a socket leave in order.
        if let Some((to, ..)) = self.datagrams.first() {
            seen.check(waits(*to), "datagram left", at, || format!("to {to}"));
        }
        for ports in syns {
            let w = &self.wires[&ports];
            seen.check(
                w.iss.is_some() || w.reset,
                "SYN without an answer",
                at,
                || format!("{ports:?}"),
            );
        }
        for (ports, w) in &self.wires {
            if w.reset {
                continue;
            }
            let Some(iss) = w.iss else {
                seen.check(
                    !w.dialled || waits(other),
                    "no SYN of a connection dialled",
                    at,
                    || format!("{ports:?}"),
                );
                seen.hit("SYN waits for the link address");
                continue;
            };
            if !w.peer || w.una != w.nxt || w.fin || w.window == 0 {
                continue;
            }
            let left = w
                .written
                .wrapping_sub(w.nxt.wrapping_sub(iss).wrapping_sub(1));
            let can = left.min(w.window);
            if left == 0 {
                seen.check(!w.closed, "no FIN after CLOSE", at, || format!("{ports:?}"));
            } else {
                seen.hit("data waits and nothing is in flight");
                seen.check(
                    can < w.mss && left > w.window && 2 * can < w.most,
                    "data left",
                    at,
                    || format!("{left} left, window {} of {}, {ports:?}", w.window, w.most),
                );
            }
        }
    }

    fn wires_owner(&self) -> u8 {
        if self.listener.is_some() { 2 } else { 1 }
    }
}

fn life(medium: Medium, seed: u64, seen: &mut Seen) {
    let mut program = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
    let mut hosts = [host(medium, 1), host(medium, 2)];
    let mut mark = 0u32;
    for ms in 0..6_000i64 {
        let now = Instant::from_millis(ms);
        for who in 0..2 {
            let at = format!("{medium:?} seed {seed} at {ms} ms host {}", who + 1);
            let h = &mut hosts[who];
            if ms < 5000 && program.below(12) == 0 {
                let pick = program.below(h.streams.len().max(1) as u64) as usize;
                let len = program.below(1800) as usize;
                match program.below(8) {
                    0 | 1 if who == 0 => {
                        let port = 1024 + ms as u16;
                        match h
                            .net
                            .connect(Endpoint::new(ip(2), 80), port, TCP, TcpOptions::new())
                        {
                            Ok(s) => {
                                h.wires.entry((port, 80)).or_default().dialled = true;
                                h.streams.push((s, (port, 80)));
                                seen.hit("connect");
                            }
                            Err(e) => {
                                seen.check(
                                    h.streams.len() + h.left >= ROWS,
                                    "CONNECT refused",
                                    &at,
                                    || format!("{e:?}, {} open, {} left", h.streams.len(), h.left),
                                );
                                seen.hit("no place for a socket");
                            }
                        }
                    }
                    2..=4 => {
                        if let Some((s, ports)) = h.streams.get(pick) {
                            let w = h.wires.entry(*ports).or_default();
                            let acked = w
                                .iss
                                .map_or(0, |iss| w.una.wrapping_sub(iss).saturating_sub(1));
                            let free = ROOM - (w.written - acked) as usize;
                            match h.net.tcp_mut(s).send(&vec![7; len]) {
                                Ok(n) => {
                                    seen.check(
                                        n == len.min(free),
                                        "SEND took another count",
                                        &at,
                                        || format!("{n} of {len}, {free} free"),
                                    );
                                    w.written += n as u32;
                                    seen.hit(if n < len { "part taken" } else { "all taken" });
                                }
                                Err(SendError::WouldBlock) => {
                                    seen.check(free == 0, "SEND refused with room", &at, || {
                                        format!("{free} free")
                                    });
                                    seen.hit("send buffer full");
                                }
                                Err(e) => {
                                    let over = w.reset || w.closed;
                                    seen.check(over, "SEND refused", &at, || format!("{e:?}"));
                                    seen.hit("send on an ended connection");
                                }
                            }
                        }
                    }
                    5 => {
                        if pick < h.streams.len() {
                            let (s, ports) = h.streams.swap_remove(pick);
                            h.wires.entry(ports).or_default().closed = true;
                            h.left += 1;
                            let dialled = h.wires[&ports].dialled;
                            if h.net.close(s).is_err() || (dialled && !h.wires[&ports].peer) {
                                h.wires.remove(&ports);
                            }
                            seen.hit("close");
                        }
                    }
                    6 => {
                        if pick < h.streams.len() && program.below(3) == 0 {
                            let (s, ports) = h.streams.swap_remove(pick);
                            let w = h.wires.entry(ports).or_default();
                            let open = w.peer && w.iss.is_some() && !w.reset;
                            let over = w.fin;
                            w.dialled = false;
                            h.left += 1;
                            h.net.abort(s).unwrap();
                            h.poll(now, seen, &at);
                            seen.check(
                                !open || over || h.wires[&ports].reset,
                                "no reset after ABORT",
                                &at,
                                || format!("{ports:?}"),
                            );
                            h.wires.entry(ports).or_default().reset = true;
                            seen.hit("abort");
                        }
                    }
                    _ => {
                        let to = if program.below(4) == 0 {
                            77
                        } else {
                            2 - who as u8
                        };
                        mark += 1;
                        let mut data = vec![1; 4 + len / 2];
                        data[..4].copy_from_slice(&mark.to_be_bytes());
                        // Nobody has port 99: the answer is an ICMP error.
                        let port = if program.below(4) == 0 { 99 } else { 53 };
                        let to_ = UdpMetadata::from(Endpoint::new(ip(to), port));
                        match h.net.udp_mut(&h.udp).send_to(&data, to_) {
                            Ok(()) => h.datagrams.push((to, mark, data.len())),
                            Err(e) => {
                                seen.check(
                                    matches!(e, UdpSendError::WouldBlock)
                                        && !h.datagrams.is_empty(),
                                    "datagram refused",
                                    &at,
                                    || format!("{e:?}"),
                                );
                                seen.hit("UDP queue full");
                            }
                        }
                    }
                }
            }
            h.poll(now, seen, &at);
            if let Some(listener) = &mut h.listener {
                while let Ok(Some(s)) = h.net.accept(listener) {
                    let from = h.net.tcp(&s).status().unwrap();
                    let port = from.remote.map_or(0, |e| e.port);
                    h.streams.push((s, (80, port)));
                    seen.hit("accept");
                }
            }
            // The program reads now and then, so the peer's window closes and opens again.
            for (s, _) in &h.streams {
                if program.below(20) == 0 {
                    let mut out = vec![0; 1 + program.below(900) as usize];
                    let _ = h.net.tcp_mut(s).recv(&mut out);
                }
            }
            if program.below(30) == 0 {
                let mut out = [0; 2048];
                if h.net.udp_mut(&h.udp).recv_from(&mut out).is_ok() {
                    seen.hit("datagram read");
                }
                h.unread = h.net.udp(&h.udp).status().unwrap().recv_queue;
            }
            h.poll(now, seen, &at);
            let frames: Vec<_> = h.link.tx.borrow_mut().drain(..).collect();
            hosts[1 - who].link.rx.borrow_mut().extend(frames);
        }
    }
}

#[test]
fn accept_whole_stack_leaves_nothing_that_may_go() {
    let mut seen = Seen::default();
    for seed in 1..=40 {
        life(Medium::Ethernet, seed, &mut seen);
        life(Medium::Ip, seed, &mut seen);
    }
    println!("{seen:#?}");
    assert!(seen.faults.is_empty());
}

/// The addresses the interface takes and shows are in force: it answers ARP for each of them. It refuses more than
/// four of a family.
#[test]
fn accept_whole_stack_holds_every_address_it_took() {
    for count in 1..=8u8 {
        let mut h = host(Medium::Ethernet, 1);
        let own: Vec<_> = (1..=count)
            .map(|last| Cidr::new(ip(last), 24).unwrap())
            .collect();
        let before = h.net.ip_addrs().to_vec();
        let taken = h.net.set_ip_addrs(&own).is_ok();
        assert_eq!(taken, count <= 4);
        let held = if taken { own } else { before };
        assert_eq!(h.net.ip_addrs()[..], held[..]);
        for last in 1..=count {
            let mut frame = vec![0xff; 6];
            frame.extend([2, 0, 0, 0, 0, 9, 8, 6, 0, 1, 8, 0, 6, 4, 0, 1]);
            frame.extend([
                2, 0, 0, 0, 0, 9, 10, 0, 0, 9, 0, 0, 0, 0, 0, 0, 10, 0, 0, last,
            ]);
            h.link.rx.borrow_mut().push_back(frame);
            h.net.poll(Instant::from_millis(1), &mut h.link);
            let replied = h.link.tx.borrow_mut().drain(..).any(|f| {
                be(&f, 12, 2) == 0x0806 && be(&f, 20, 2) == 2 && f[28..32] == [10, 0, 0, last]
            });
            assert_eq!(
                replied,
                held.iter().any(|a| a.address() == ip(last)),
                "{count} addresses asked, ARP for 10.0.0.{last}"
            );
        }
    }
}

/// What a setting is refused for.
#[test]
fn accept_whole_stack_refuses_settings_for_a_named_reason() {
    let mut h = host(Medium::Ethernet, 1);
    let v4 = |a, b, c, d, prefix| Cidr::new(Address::V4([a, b, c, d]), prefix).unwrap();
    let v6 = |a, d| Cidr::new(Address::from(Ipv6Address::new(a, 0, 0, 0, 0, 0, 0, d)), 64).unwrap();
    for refused in [
        vec![v4(0, 0, 0, 7, 24)],
        vec![v4(127, 0, 0, 1, 8)],
        vec![v4(224, 0, 0, 5, 24)],
        vec![v4(240, 0, 0, 1, 24)],
        vec![v4(255, 255, 255, 255, 32)],
        vec![v4(10, 0, 0, 255, 24)],
        vec![v4(10, 0, 0, 1, 24), v4(10, 0, 0, 255, 32)],
        vec![v4(10, 0, 0, 1, 0)],
        vec![v6(0, 0)],
        vec![v6(0, 1)],
        vec![v6(0xff02, 1)],
    ] {
        assert!(h.net.set_ip_addrs(&refused).is_err(), "{refused:?}");
    }
    for taken in [
        vec![v4(10, 0, 0, 0, 24)],
        vec![v4(10, 0, 0, 255, 31)],
        vec![v4(10, 0, 0, 255, 32)],
        vec![v4(1, 0, 0, 1, 8), v6(0xfe80, 1), v6(0x2001, 1)],
        vec![],
    ] {
        assert!(h.net.set_ip_addrs(&taken).is_ok(), "{taken:?}");
        assert_eq!(h.net.ip_addrs()[..], taken[..]);
    }
    for (address, taken) in [
        ([0; 6], false),
        ([1, 0, 0, 0, 0, 1], false),
        ([2, 0, 0, 0, 0, 3], true),
    ] {
        let address = HardwareAddress::Ethernet(EthernetAddress(address));
        assert_eq!(h.net.set_hardware_addr(address).is_ok(), taken);
    }
    assert!(h.net.set_hardware_addr(HardwareAddress::Ip).is_err());
    let mut bare = host(Medium::Ip, 1);
    assert!(bare.net.set_hardware_addr(HardwareAddress::Ip).is_ok());
    let some = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, 3]));
    assert!(bare.net.set_hardware_addr(some).is_err());
}
