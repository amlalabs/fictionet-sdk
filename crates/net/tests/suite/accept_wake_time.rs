//! `poll_at` is in time and not early, checked through public calls alone: the native run
//! beside `NetAccept.WakesAreInTime`. Two pairs of hosts live the same life over links
//! that lose the same frames. One pair is polled every millisecond, the other only when a frame
//! came, the program called, or `poll_at` says so. Both must send the same frames at the
//! same times.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::{BTreeMap, VecDeque};
use std::rc::Rc;

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet, TcpListener, TcpStream, UdpMetadata, UdpSocket};

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(2048).send_bytes(2048);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(4096);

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
    rx: Queue,
    tx: Queue,
    frame: Vec<u8>,
    /// The device has no room for a frame.
    full: bool,
}

impl Device for Link {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.frame = self.rx.borrow_mut().pop_front()?;
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        (!self.full).then_some(&mut self.frame[..])
    }
    fn send(&mut self) {
        self.tx
            .borrow_mut()
            .push_back(core::mem::take(&mut self.frame));
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ethernet,
            max_transmission_unit: 1514,
            ..DeviceCapabilities::default()
        }
    }
}

const fn ip(last: u8) -> Address {
    Address::V4([10, 0, 0, last])
}

struct Host {
    link: Link,
    net: OwnedNet,
    listener: Option<TcpListener>,
    streams: Vec<TcpStream>,
    udp: UdpSocket,
}

fn host(last: u8) -> Host {
    let mut link = Link {
        rx: Queue::default(),
        tx: Queue::default(),
        frame: Vec::new(),
        full: false,
    };
    let mut net = Net::builder(
        HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last])),
        super::secrets_of(u64::from(last), last),
    )
    .tcp_capacity(4)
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
    }
}

type Arms = BTreeMap<&'static str, u64>;

/// One life of a pair: every frame sent, with when and by whom.
fn life(seed: u64, sleeps: bool, arms: &mut Arms) -> Vec<(i64, usize, Vec<u8>)> {
    let mut program = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
    let mut loss = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x55);
    let mut hosts = [host(1), host(2)];
    let mut log = Vec::new();
    let mut hit = |arm| *arms.entry(arm).or_default() += 1;
    for ms in 0..20_000i64 {
        let now = Instant::from_millis(ms);
        let mut called = [ms == 0; 2];
        if ms < 8000 && program.below(40) == 0 {
            let who = program.below(2) as usize;
            let what = program.below(6);
            let len = program.below(1800) as usize;
            let h = &mut hosts[who];
            called[who] = true;
            match what {
                0 if who == 0 && h.streams.len() < 3 => {
                    let to = Endpoint::new(ip(2), 80);
                    if let Ok(s) = h.net.connect(to, 1024 + ms as u16, TCP, TcpOptions::new()) {
                        h.streams.push(s);
                    }
                }
                1 | 2 => {
                    if let Some(s) = h.streams.first() {
                        let _ = h.net.tcp_mut(s).send(&vec![7; len]);
                    }
                }
                3 => {
                    if let Some(s) = h.streams.pop() {
                        let _ = h.net.close(s);
                    }
                }
                4 => {
                    let to = Endpoint::new(ip(2 - who as u8), 53);
                    let _ = h
                        .net
                        .udp_mut(&h.udp)
                        .send_to(&vec![1; len / 2], UdpMetadata::from(to));
                }
                // To an address where nothing answers.
                _ => {
                    let to = Endpoint::new(ip(77), 53);
                    let _ = h
                        .net
                        .udp_mut(&h.udp)
                        .send_to(&[1; 9], UdpMetadata::from(to));
                }
            }
        }
        for who in 0..2 {
            let h = &mut hosts[who];
            let due = h.net.poll_at(now);
            let came = !h.link.rx.borrow().is_empty();
            if sleeps && !called[who] && !came && !due.is_some_and(|at| at <= now) {
                continue;
            }
            let woken = !called[who] && !came;
            h.net.poll(now, &mut h.link);
            if let Some(listener) = &mut h.listener {
                while let Ok(Some(s)) = h.net.accept(listener) {
                    h.streams.push(s);
                }
            }
            for s in &h.streams {
                let mut out = [0; 4096];
                let _ = h.net.tcp_mut(s).recv(&mut out);
            }
            let sent: Vec<_> = h.link.tx.borrow_mut().drain(..).collect();
            if sleeps {
                hit(match (woken, sent.is_empty()) {
                    (true, true) => "woken, sent nothing",
                    (true, false) => "woken, sent",
                    _ => "polled for a frame or a call",
                });
                // Reading may have opened a window, so ask again after one more poll.
                h.net.poll(now, &mut h.link);
                let more: Vec<_> = h.link.tx.borrow_mut().drain(..).collect();
                assert_ne!(
                    h.net.poll_at(now),
                    Some(now),
                    "seed {seed} at {ms} ms host {who}: a poll left it at once again"
                );
                for frame in sent.into_iter().chain(more) {
                    log.push((ms, who, frame));
                }
            } else {
                h.net.poll(now, &mut h.link);
                log.extend(sent.into_iter().map(|frame| (ms, who, frame)));
                let more: Vec<_> = h.link.tx.borrow_mut().drain(..).collect();
                log.extend(more.into_iter().map(|frame| (ms, who, frame)));
            }
        }
        // The link: one millisecond of delay, and the same losses for both lives.
        let from = log.partition_point(|(at, ..)| *at < ms);
        for (_, who, frame) in &log[from..] {
            if loss.below(6) == 0 {
                hit("frame lost");
            } else {
                hosts[1 - who].link.rx.borrow_mut().push_back(frame.clone());
            }
        }
    }
    log
}

#[test]
fn wake_polled_only_when_told_sends_the_same_at_the_same_times() {
    let mut arms = Arms::new();
    let mut frames = 0;
    for seed in 1..=30 {
        let every = life(seed, false, &mut arms);
        let told = life(seed, true, &mut arms);
        frames += told.len();
        for (a, b) in every.iter().zip(&told) {
            assert_eq!((a.0, a.1, a.2.len()), (b.0, b.1, b.2.len()), "seed {seed}");
            assert_eq!(a.2, b.2, "seed {seed}");
        }
        assert_eq!(every.len(), told.len(), "seed {seed}");
    }
    println!("{frames} frames, {arms:?}");
    assert_eq!(arms.len(), 4);
}

/// Whether the frame is a TCP segment.
fn is_tcp(frame: &[u8]) -> bool {
    frame[12..14] == [8, 0] && frame[23] == 6
}

/// Whether the frame is a TCP segment with text or a FIN.
fn has_text_or_fin(frame: &[u8]) -> bool {
    let two = |at: usize| u16::from_be_bytes([frame[at], frame[at + 1]]);
    let header = usize::from(frame[46] >> 4) * 4;
    is_tcp(frame) && (usize::from(two(16)) > 20 + header || frame[47] & 1 == 1)
}

/// The program sleeps, and calls before it polls. What a small window holds back goes the
/// override timeout after the poll that follows the call, however old the last poll before it
/// is (RFC 9293 section 3.8.6.2.1). A window that closed seconds ago is probed in that poll:
/// it "has existed for the retransmission timeout period" (section 3.8.6.1), with an empty
/// segment.
#[test]
fn a_call_after_a_sleep_waits_from_the_next_poll() {
    const LAST: i64 = 4000;
    for (left, wait) in [(300, 200), (0, 0)] {
        for (closes, sleep) in [0, 50, 100, 150, 199, 200, 500, 999, 1001, 1002, 5000]
            .into_iter()
            .flat_map(|sleep| [(false, sleep), (true, sleep)])
        {
            let mut hosts = [host(1), host(2)];
            let mut sent = None;
            let called = LAST + sleep;
            for ms in 0..called + 2000 {
                let now = Instant::from_millis(ms);
                for (who, h) in hosts.iter_mut().enumerate() {
                    if who == 0 && ms == called {
                        let send = h.net.tcp_mut(&h.streams[0]).send(&[7; 400]);
                        assert_eq!(send, Ok(400));
                        if closes {
                            let s = h.streams.pop().unwrap();
                            h.net.close(s).unwrap();
                        }
                        assert_eq!(h.net.poll_at(now), Some(now));
                    }
                    let told = h.net.poll_at(now).is_some_and(|at| at <= now);
                    let came = !h.link.rx.borrow().is_empty();
                    if who == 1 || ms <= LAST || ms == called || told || came {
                        h.net.poll(now, &mut h.link);
                    }
                    if let Some(listener) = &mut h.listener {
                        // The program never reads, so its window stays as it is.
                        while let Ok(Some(s)) = h.net.accept(listener) {
                            h.streams.push(s);
                        }
                    }
                    if who == 0 && ms == 0 {
                        let to = Endpoint::new(ip(2), 80);
                        h.streams
                            .push(h.net.connect(to, 1024, TCP, TcpOptions::new()).unwrap());
                    }
                    if who == 0 && ms == 10 {
                        let first = vec![7; 2048 - left];
                        assert_eq!(h.net.tcp_mut(&h.streams[0]).send(&first), Ok(first.len()));
                    }
                }
                for who in 0..2 {
                    let frames: Vec<_> = hosts[who].link.tx.borrow_mut().drain(..).collect();
                    for frame in frames {
                        let goes = has_text_or_fin(&frame) || (left == 0 && is_tcp(&frame));
                        if who == 0 && ms >= LAST && goes {
                            sent.get_or_insert(ms);
                        }
                        hosts[1 - who].link.rx.borrow_mut().push_back(frame);
                    }
                }
            }
            assert_eq!(
                sent,
                Some(called + wait),
                "window {left}, slept {sleep}, closes {closes}"
            );
        }
    }
}

/// What the device had no room for.
#[derive(Clone, Copy, Debug)]
enum Refused {
    Nothing,
    ArpReply,
    /// A segment of this one of the two connections.
    SegmentOf(usize),
}

/// Text is written behind a small window, by copy or in place, and the next poll ends because the device has no room for
/// an ARP reply, or for a segment of another connection. The text has waited since that poll, so a
/// poll 5 s later sends what fits (RFC 9293 section 3.8.6.2.1: "The override timeout should be in the
/// range 0.1 - 1.0 seconds").
#[test]
fn text_waits_from_a_poll_in_which_the_device_was_full() {
    const LAST: i64 = 4000;
    let mut went = Vec::new();
    for (refused, in_place) in [
        Refused::Nothing,
        Refused::ArpReply,
        Refused::SegmentOf(0),
        Refused::SegmentOf(1),
    ]
    .into_iter()
    .flat_map(|refused| [(refused, false), (refused, true)])
    {
        let held = usize::from(matches!(refused, Refused::SegmentOf(0)));
        let mut hosts = [host(1), host(2)];
        let mut sent = None;
        for ms in 0..LAST + 7000 {
            let now = Instant::from_millis(ms);
            for (who, h) in hosts.iter_mut().enumerate() {
                if who == 0 && ms == LAST {
                    let mut stream = h.net.tcp_mut(&h.streams[held]);
                    let send = if in_place {
                        stream.send_with(|room| {
                            room[..400].fill(7);
                            (400, 400)
                        })
                    } else {
                        stream.send(&[7; 400])
                    };
                    assert_eq!(send, Ok(400));
                    match refused {
                        Refused::Nothing => {}
                        Refused::ArpReply => {
                            let mut arp = vec![0xff; 6];
                            arp.extend([2, 0, 0, 0, 0, 2, 8, 6, 0, 1, 8, 0, 6, 4, 0, 1]);
                            arp.extend([2, 0, 0, 0, 0, 2, 10, 0, 0, 2]);
                            arp.extend([0, 0, 0, 0, 0, 0, 10, 0, 0, 1]);
                            h.link.rx.borrow_mut().push_back(arp);
                        }
                        Refused::SegmentOf(at) => {
                            let send = h.net.tcp_mut(&h.streams[at]).send(&[7; 100]);
                            assert_eq!(send, Ok(100));
                        }
                    }
                    h.link.full = !matches!(refused, Refused::Nothing);
                }
                let sleeps = who == 0 && LAST < ms && ms < LAST + 5000;
                if !sleeps {
                    h.net.poll(now, &mut h.link);
                }
                h.link.full = false;
                if let Some(listener) = &mut h.listener {
                    while let Ok(Some(s)) = h.net.accept(listener) {
                        h.streams.push(s);
                    }
                }
                if who == 0 && (ms == 0 || ms == 100) {
                    let to = Endpoint::new(ip(2), 80);
                    let port = 1024 + h.streams.len() as u16;
                    h.streams
                        .push(h.net.connect(to, port, TCP, TcpOptions::new()).unwrap());
                }
                if who == 0 && ms == 200 {
                    let first = vec![7; 2048 - 300];
                    let send = h.net.tcp_mut(&h.streams[held]).send(&first);
                    assert_eq!(send, Ok(first.len()));
                }
            }
            for who in 0..2 {
                let frames: Vec<_> = hosts[who].link.tx.borrow_mut().drain(..).collect();
                for frame in frames {
                    // The source port of a segment, behind the Ethernet and the IPv4 header.
                    let port = 1024 + held as u16;
                    if who == 0
                        && ms >= LAST
                        && has_text_or_fin(&frame)
                        && frame[34..36] == port.to_be_bytes()
                    {
                        sent.get_or_insert(ms);
                    }
                    hosts[1 - who].link.rx.borrow_mut().push_back(frame);
                }
            }
        }
        went.push((refused, in_place, sent));
    }
    assert!(
        went.iter().all(|(.., sent)| *sent == Some(LAST + 5000)),
        "{went:?}"
    );
}

/// Text is written behind a small window, and the peer's own SYN,ACK comes again, taken by a poll that only
/// receives. The text has waited since that segment, though TCP refuses it, so a poll 5 s later
/// sends what fits (RFC 9293 section 3.8.6.2.1).
#[test]
fn text_waits_from_a_syn_ack_that_comes_again() {
    const LAST: i64 = 4000;
    let mut hosts = [host(1), host(2)];
    let mut syn_ack = None;
    let mut sent = None;
    for ms in 0..LAST + 7000 {
        let now = Instant::from_millis(ms);
        for (who, h) in hosts.iter_mut().enumerate() {
            if who == 0 && ms == LAST {
                let send = h.net.tcp_mut(&h.streams[0]).send(&[7; 400]);
                assert_eq!(send, Ok(400));
                h.link.rx.borrow_mut().extend(syn_ack.take());
                h.net.poll_ingress_single(now, &mut h.link);
                assert!(h.link.rx.borrow().is_empty());
            }
            let sleeps = who == 0 && LAST <= ms && ms < LAST + 5000;
            if !sleeps {
                h.net.poll(now, &mut h.link);
            }
            if let Some(listener) = &mut h.listener {
                while let Ok(Some(s)) = h.net.accept(listener) {
                    h.streams.push(s);
                }
            }
            if who == 0 && ms == 0 {
                let to = Endpoint::new(ip(2), 80);
                h.streams
                    .push(h.net.connect(to, 1024, TCP, TcpOptions::new()).unwrap());
            }
            if who == 0 && ms == 10 {
                let first = vec![7; 2048 - 300];
                assert_eq!(h.net.tcp_mut(&h.streams[0]).send(&first), Ok(first.len()));
            }
        }
        for who in 0..2 {
            let frames: Vec<_> = hosts[who].link.tx.borrow_mut().drain(..).collect();
            for frame in frames {
                if who == 0 && ms >= LAST && has_text_or_fin(&frame) {
                    sent.get_or_insert(ms);
                }
                // The first segment of the peer: IPv4, TCP.
                if who == 1 && syn_ack.is_none() && ms < LAST && frame[12..14] == [8, 0] {
                    assert_eq!((frame[23], frame[47] & 0x12), (6, 0x12));
                    syn_ack = Some(frame.clone());
                }
                hosts[1 - who].link.rx.borrow_mut().push_back(frame);
            }
        }
    }
    assert_eq!(sent, Some(LAST + 5000));
}
