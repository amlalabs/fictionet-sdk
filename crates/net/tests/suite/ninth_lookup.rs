//! More on-link hosts are looked up than the ARP table has places (eight). A
//! lookup keeps its place through its three requests, a second apart; a second
//! after the third its failure is told and the place is free at once. So each
//! host has its turn, none is told unreachable without its three requests, and
//! none is asked for twice within a second (RFC 1122 section 2.3.2.1).

use std::collections::{BTreeSet, VecDeque};

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet, UdpSocket};

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(1024).send_bytes(1024);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(2048);

const MAC: [u8; 6] = [2, 0, 0, 0, 0, 1];
/// The last octet of the first host looked up.
const FIRST: u8 = 100;
/// Room for every frame.
const ALL: usize = usize::MAX;

/// An Ethernet device that takes `room` more frames, keeps the ones sent,
/// and gives the stack the frames in `rx`.
struct Port {
    room: usize,
    rx: VecDeque<Vec<u8>>,
    held: Vec<u8>,
    frame: Vec<u8>,
    sent: Vec<Vec<u8>>,
}

impl Device for Port {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.held = self.rx.pop_front()?;
        Some(&self.held)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        if self.room == 0 {
            return None;
        }
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        if self.room != ALL {
            self.room -= 1;
        }
        self.sent.push(core::mem::take(&mut self.frame));
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ethernet,
            max_transmission_unit: 1514,
            ..DeviceCapabilities::default()
        }
    }
}

const fn t(ms: i64) -> Instant {
    Instant::from_millis(ms)
}

const fn on_link(host: u8) -> Address {
    Address::V4([10, 0, 0, host])
}

/// The last octet of the address an ARP request asks for.
pub fn asked_for(frame: &[u8]) -> Option<u8> {
    (frame.len() >= 42 && frame[12..14] == [0x08, 0x06] && frame[20..22] == [0, 1])
        .then(|| frame[41])
}

/// The reply of the host 10.0.0.`host`, at the link address `mac`.
pub fn reply(host: u8, mac: [u8; 6]) -> Vec<u8> {
    let mut frame = [&MAC[..], &mac, &[8, 6, 0, 1, 8, 0, 6, 4, 0, 2], &mac].concat();
    frame.extend([10, 0, 0, host]);
    frame.extend(MAC);
    frame.extend([10, 0, 0, 1]);
    frame.resize(60, 0);
    frame
}

const fn new_port() -> Port {
    Port {
        room: ALL,
        rx: VecDeque::new(),
        held: Vec::new(),
        frame: Vec::new(),
        sent: Vec::new(),
    }
}

/// An Echo Request of the ninth host.
fn echo_request() -> Vec<u8> {
    let icmp = [8u8, 0, 0, 0, 0, 1, 0, 1];
    let mut ip = vec![
        0x45,
        0,
        0,
        28,
        0,
        1,
        0,
        0,
        64,
        1,
        0,
        0,
        10,
        0,
        0,
        FIRST + 8,
        10,
        0,
        0,
        1,
    ];
    let sum = |b: &[u8]| {
        let mut s: u32 = b
            .chunks(2)
            .map(|c| u32::from(c[0]) << 8 | u32::from(c[1]))
            .sum();
        while s > 0xffff {
            s = (s & 0xffff) + (s >> 16);
        }
        !(s as u16)
    };
    let c = sum(&ip).to_be_bytes();
    ip[10..12].copy_from_slice(&c);
    let mut icmp = icmp.to_vec();
    let c = sum(&icmp).to_be_bytes();
    icmp[2..4].copy_from_slice(&c);
    let mut frame = [&MAC[..], &[2, 0, 0, 0, 1, 8], &[8, 0]].concat();
    frame.extend(ip);
    frame.extend(icmp);
    frame.resize(60, 0);
    frame
}

/// How long a send to a host that failed is refused.
const HOLD: i64 = 3000;

/// Which hosts answer an ARP request, and how long after it.
#[derive(Clone, Copy)]
struct Answers {
    from: u8,
    after: i64,
}

/// A network with one UDP socket for each of `n` hosts, and what went on.
struct World {
    port: Port,
    net: OwnedNet,
    sockets: Vec<UdpSocket>,
    answers: Option<Answers>,
    /// Replies under way, as (arrival, host).
    replies: Vec<(i64, u8)>,
    /// Hosts whose datagram waits.
    waits: BTreeSet<u8>,
    /// Every ARP request, as (time, host).
    asked: Vec<(i64, u8)>,
    /// Every failure told outside a hold, as (time, host).
    told: Vec<(i64, u8)>,
    /// Every datagram that went, as (time, host).
    went: Vec<(i64, u8)>,
}

fn world(n: u8) -> World {
    let mut port = new_port();
    let hardware = HardwareAddress::Ethernet(EthernetAddress(MAC));
    let mut net = Net::builder(hardware, super::secrets_of(1351, 1))
        .neighbors(8)
        .tcp_capacity(1)
        .udp_capacity(44)
        .build(&mut port, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(on_link(1), 24).unwrap()])
        .unwrap();
    for ms in 0..5 {
        net.poll(t(ms), &mut port);
    }
    port.sent.clear();
    let sockets = (0..n)
        .map(|k| {
            net.bind_udp(41_000 + u16::from(k), UDP, UdpOptions::new())
                .unwrap()
        })
        .collect();
    World {
        port,
        net,
        sockets,
        answers: None,
        replies: Vec::new(),
        waits: BTreeSet::new(),
        asked: Vec::new(),
        told: Vec::new(),
        went: Vec::new(),
    }
}

impl World {
    /// When the last hold of `h` ends, or 0.
    fn held_until(&self, h: u8) -> i64 {
        let of = self.told.iter().filter(|x| x.1 == h);
        of.map(|x| x.0 + HOLD).max().unwrap_or(0)
    }

    /// The requests for `h` since its last failure.
    fn tries(&self, h: u8) -> usize {
        let since = self.held_until(h);
        self.asked
            .iter()
            .filter(|x| x.1 == h && x.0 >= since)
            .count()
    }

    /// The rule lets a request for `hop` wait at `now`: it was asked for less
    /// than a second ago, or eight others were, in lookups of at most three
    /// requests that have not failed.
    fn may_wait(&self, now: i64, hop: u8) -> bool {
        let recent = self.asked.iter().filter(|x| now < x.0 + 1000);
        let asked: BTreeSet<u8> = recent.map(|x| x.1).collect();
        let keeps = |a: &&u8| **a != hop && self.tries(**a) <= 3 && now >= self.held_until(**a);
        asked.contains(&hop) || asked.iter().filter(keeps).count() >= 8
    }

    fn send(&mut self, h: u8) {
        let socket = &self.sockets[usize::from(h - FIRST)];
        let to = Endpoint::new(on_link(h), 9);
        if self.net.udp_mut(socket).send_to(b"anyone", to).is_ok() {
            self.waits.insert(h);
        }
    }

    fn send_all(&mut self) {
        (0..self.sockets.len()).for_each(|k| self.send(FIRST + k as u8));
    }

    /// Polls at `ms` and checks the rules; answers when to poll next.
    fn poll(&mut self, ms: i64) -> Option<i64> {
        for (_, h) in self.replies.extract_if(.., |x| x.0 <= ms) {
            self.port.rx.push_back(reply(h, [2, 0, 0, 0, 1, h]));
        }
        self.net.poll(t(ms), &mut self.port);
        for frame in std::mem::take(&mut self.port.sent) {
            if let Some(h) = asked_for(&frame) {
                let before = self.asked.iter().rfind(|x| x.1 == h);
                assert!(
                    before.is_none_or(|x| ms >= x.0 + 1000),
                    "{h} asked for at {ms} and at {before:?}"
                );
                assert!(
                    ms >= self.held_until(h),
                    "{h} asked for in its hold, at {ms}"
                );
                self.asked.push((ms, h));
                if let Some(answers) = self.answers.filter(|a| h >= a.from) {
                    self.replies.push((ms + answers.after, h));
                }
            } else if frame[12..14] == [8, 0] {
                self.went.push((ms, frame[33]));
                self.waits.remove(&frame[33]);
            }
        }
        for k in 0..self.sockets.len() {
            let h = FIRST + k as u8;
            if let Ok(Some(_)) = self.net.udp_mut(&self.sockets[k]).take_error() {
                if ms >= self.held_until(h) {
                    let last = self.asked.iter().rfind(|x| x.1 == h).map(|x| x.0);
                    assert_eq!(self.tries(h), 3, "{h} told at {ms}");
                    assert!(last.unwrap() + 1000 <= ms, "{h} told at {ms}");
                    self.told.push((ms, h));
                }
                self.waits.remove(&h);
            }
        }
        let next = self.net.poll_at(t(ms)).map(|x| x.total_micros() / 1000);
        let reply = self.replies.iter().map(|x| x.0).min();
        let next = next.into_iter().chain(reply).min();
        if self.port.room == ALL {
            for h in &self.waits {
                assert!(self.may_wait(ms, *h), "{h} waits at {ms}");
                let free = (ms + 1..=ms + 1000)
                    .find(|x| !self.may_wait(*x, *h))
                    .unwrap();
                assert!(next.is_some_and(|x| x <= free), "{h} is due at {free}");
            }
        }
        next
    }

    fn run(&mut self, from: i64, end: i64) {
        let mut at = from;
        while at <= end {
            match self.poll(at) {
                Some(then) => at = at.max(then),
                None => break,
            }
        }
    }
}

fn times(of: &[(i64, u8)], h: u8) -> Vec<i64> {
    of.iter().filter(|x| x.1 == h).map(|x| x.0).collect()
}

/// Of 9 to 40 silent hosts, eight at a time have their three requests and are
/// told, and the next eight are asked for at that moment.
#[test]
fn silent_hosts_are_asked_for_eight_at_a_time() {
    for n in [9, 12, 16, 20, 40] {
        let mut w = world(n);
        w.send_all();
        w.run(5000, 60_000);
        for k in 0..n {
            let first = 5000 + 3000 * i64::from(k / 8);
            let h = FIRST + k;
            assert_eq!(times(&w.asked, h), [first, first + 1000, first + 2000]);
            assert_eq!(times(&w.told, h), [first + 3000], "{n} hosts, {h}");
        }
    }
}

/// Hosts that are sent to again each second, in their hold or not: each still
/// has its turns, and each turn is of three requests.
#[test]
fn silent_hosts_sent_to_again_leave_no_host_out() {
    for n in [8, 9, 12, 16, 20, 40] {
        let mut w = world(n);
        for at in (5000..120_000).step_by(1000) {
            for h in FIRST..FIRST + n {
                if !w.waits.contains(&h) {
                    w.send(h);
                }
            }
            w.run(at, at + 999);
        }
        for h in FIRST..FIRST + n {
            assert!(times(&w.told, h).len() >= 3, "{n} hosts, {h}");
        }
    }
}

/// Nine hosts that answer after 50 ms: none is told unreachable. The ninth is
/// asked for when the requests of the others are a second old: until then
/// each place keeps the time of its request.
#[test]
fn none_of_nine_live_hosts_is_told_unreachable() {
    let mut w = world(9);
    w.answers = Some(Answers {
        from: FIRST,
        after: 50,
    });
    w.send_all();
    w.run(5000, 60_000);
    assert_eq!(w.told, []);
    assert_eq!(times(&w.asked, FIRST + 8), [6000]);
    for k in 0..9 {
        let went = if k == 8 { 6050 } else { 5050 };
        assert_eq!(times(&w.went, FIRST + k), [went]);
    }
}

/// Eight silent hosts and a live ninth, whose datagram goes once the eight
/// have failed, also when the eight are sent to again at that moment.
#[test]
fn a_live_ninth_host_has_its_datagram_after_eight_silent_ones_fail() {
    for again in [false, true] {
        let mut w = world(9);
        w.answers = Some(Answers {
            from: FIRST + 8,
            after: 50,
        });
        w.send_all();
        let mut at = 5000;
        while at <= 14_000 {
            let failed = w.told.len();
            let next = w.poll(at);
            if again && w.told.len() > failed {
                (FIRST..FIRST + 8).for_each(|h| w.send(h));
            }
            // A send asks for a poll now.
            let next = if w.told.len() > failed {
                Some(at)
            } else {
                next
            };
            match next {
                Some(then) => at = at.max(then),
                None => break,
            }
        }
        for h in FIRST..FIRST + 8 {
            assert_eq!(times(&w.asked, h), [5000, 6000, 7000], "again {again}");
            assert_eq!(times(&w.told, h), [8000]);
        }
        assert_eq!(times(&w.asked, FIRST + 8), [8000]);
        assert_eq!(times(&w.went, FIRST + 8), [8050]);
    }
}

/// A host's reply comes a second after its request, when its place may be taken
/// again. The datagram or echo reply to the ninth host is served before it, and
/// takes the place only once the datagram that waited for the reply has gone.
#[test]
fn a_late_reply_lets_the_datagram_go_before_the_ninth_takes_the_place() {
    for echo in [false, true] {
        let mut w = world(9);
        (FIRST..FIRST + 8).for_each(|h| w.send(h));
        w.poll(5000);
        if echo {
            w.port.rx.push_back(echo_request());
        } else {
            w.send(FIRST + 8);
        }
        w.poll(5100);
        w.replies.push((6000, FIRST));
        w.poll(6000);
        assert_eq!(times(&w.went, FIRST), [6000], "echo {echo}");
        assert_eq!(times(&w.asked, FIRST + 8), [6000], "echo {echo}");
    }
}

/// The reply to the ninth host waits behind a SYN, whose neighbour's place its
/// lookup would take. The device refuses the SYN and the connection is
/// aborted: nothing goes first any more, and the stack asks for a poll in which
/// the ninth is looked up.
#[test]
fn a_lookup_put_off_asks_for_a_poll_when_the_refused_segment_is_gone() {
    let mut w = world(9);
    w.answers = Some(Answers {
        from: FIRST,
        after: 100,
    });
    (FIRST..FIRST + 8).for_each(|h| w.send(h));
    w.run(5000, 5100);
    let stream = w
        .net
        .connect((on_link(FIRST), 80), 42_000, TCP, TcpOptions::new())
        .unwrap();
    w.port.rx.push_back(echo_request());
    w.port.room = 0;
    w.net.poll(t(7000), &mut w.port);
    w.port.room = ALL;
    w.net.abort(stream).unwrap();
    assert_eq!(w.net.poll_at(t(7000)), Some(t(7000)));
    w.poll(7000);
    assert_eq!(times(&w.asked, FIRST + 8), [7000]);
}

/// A device that takes no frame when the first eight are to be asked for again
/// delays them; each still has its three requests before it is told.
#[test]
fn a_full_device_takes_no_request_from_a_lookup() {
    for n in [9, 10, 12] {
        let mut w = world(n);
        let other = w.net.bind_udp(43_000, UDP, UdpOptions::new()).unwrap();
        w.send_all();
        w.poll(5000);
        let everyone = Endpoint::new(Address::V4([255, 255, 255, 255]), 9);
        w.net.udp_mut(&other).send_to(b"all", everyone).unwrap();
        w.port.room = 0;
        w.poll(6000);
        w.port.room = ALL;
        w.run(6001, 60_000);
        for k in 0..n {
            let h = FIRST + k;
            let due = if k < 8 {
                [5000, 6001, 7001]
            } else {
                [8001, 9001, 10_001]
            };
            assert_eq!(times(&w.asked, h), due, "{n} hosts, {h}");
            assert_eq!(times(&w.told, h), [due[2] + 1000]);
        }
    }
}

/// A host that failed long ago is a host like the others.
#[test]
fn a_host_that_failed_long_ago_takes_its_turn() {
    for silent in [FIRST, FIRST + 3, FIRST + 7] {
        let mut w = world(9);
        w.send(silent);
        w.run(5000, 59_000);
        assert_eq!(times(&w.told, silent), [8000]);
        w.send(silent);
        w.poll(60_000);
        let others = (FIRST..FIRST + 9).filter(|h| *h != silent);
        others.for_each(|h| w.send(h));
        w.run(60_000, 90_000);
        assert_eq!(times(&w.told, silent), [8000, 63_000]);
        // One of the others waits for the first place to free.
        let mut last: Vec<_> = (FIRST..FIRST + 9)
            .map(|h| times(&w.told, h).pop().unwrap())
            .collect();
        last.sort_unstable();
        assert_eq!(last[..8], [63_000; 8]);
        assert_eq!(last[8], 66_000);
    }
}

/// An echo reply to a ninth host waits for a place as a datagram does.
#[test]
fn an_echo_reply_to_a_ninth_host_waits_for_a_place() {
    let mut w = world(8);
    w.send_all();
    w.poll(5000);
    w.port.rx.push_back(echo_request());
    let peer = FIRST + 8;
    for ms in [5000, 6000, 7000] {
        w.poll(ms);
        assert!(times(&w.asked, peer).is_empty(), "at {ms} ms");
        let due = t(ms + 1000);
        for now in [t(ms), Instant::from_micros(ms * 1000 + 237)] {
            let wake = w.net.poll_at(now);
            assert!(
                wake.is_some_and(|at| at < t(ms + 1001)),
                "{now:?}: {wake:?}"
            );
        }

        let before = Instant::from_micros(due.total_micros() - 1);
        w.net.poll(before, &mut w.port);
        assert!(!w.port.sent.iter().any(|f| asked_for(f) == Some(peer)));
    }
    w.run(8000, 14_000);
    assert_eq!(times(&w.asked, peer).first(), Some(&8000));
}

/// The eight hosts answer; the ninth's request still waits for a place whose
/// request is a second old, and `poll_at` names that time.
#[test]
fn poll_at_names_the_time_of_a_waiting_request() {
    for echo in [false, true] {
        let mut w = world(9);
        (FIRST..FIRST + 8).for_each(|h| w.send(h));
        w.poll(5000);
        if echo {
            w.port.rx.push_back(echo_request());
        } else {
            w.send(FIRST + 8);
        }
        w.poll(5000);
        for k in 0..8 {
            w.port
                .rx
                .push_back(reply(FIRST + k, [2, 0, 0, 0, 1, FIRST + k]));
        }
        w.run(5001, 14_000);
        assert_eq!(
            times(&w.asked, FIRST + 8).first(),
            Some(&6000),
            "echo {echo}"
        );
    }
}
