//! After a poll that sends, in which the device refused no frame, nothing is due at the poll's
//! own time: `poll_at` asked right after it, at the same time, answers a later time or none.
//! Checked through public calls alone: the native run beside `PollDoes` (`AllDone` for Link,
//! IP and TCP). Pairs of hosts live random lives over a link that loses frames, on Ethernet and
//! on bare IP, with one TCP row and with four, polled by `poll` and by `poll_egress`.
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

/// A device that takes every frame.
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
            max_transmission_unit: if self.medium == Medium::Ethernet {
                1514
            } else {
                1500
            },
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

fn host(last: u8, medium: Medium, rows: usize) -> Host {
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
        .tcp_capacity(rows)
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

type Arms = BTreeMap<String, u64>;

/// One life of a pair. After each poll that sends, `poll_at` at the poll's time is asked before
/// any other call.
fn life(seed: u64, medium: Medium, rows: usize, arms: &mut Arms) {
    let mut program = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
    let mut loss = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x55);
    let mut hosts = [host(1, medium, rows), host(2, medium, rows)];
    for ms in 0..12_000i64 {
        let now = Instant::from_millis(ms);
        if ms < 8000 && program.below(40) == 0 {
            let who = program.below(2) as usize;
            let what = program.below(6);
            let len = program.below(1800) as usize;
            let h = &mut hosts[who];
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
        let mut sent = Vec::new();
        for (who, h) in hosts.iter_mut().enumerate() {
            // Mostly `poll`; now and then `poll_egress`, which reads no frame.
            let egress_only = program.below(8) == 0;
            if egress_only {
                h.net.poll_egress(now, &mut h.link);
            } else {
                h.net.poll(now, &mut h.link);
            }
            let due = h.net.poll_at(now);
            let frames: Vec<_> = h.link.tx.borrow_mut().drain(..).collect();
            assert!(
                !due.is_some_and(|at| at <= now),
                "seed {seed} {medium:?} rows {rows} at {ms} ms host {who}: after a poll \
                 (egress only: {egress_only}) that sent {:?} octets and was refused no frame, \
                 poll_at answers {due:?}",
                frames.iter().map(Vec::len).collect::<Vec<_>>()
            );
            let arm = format!(
                "{medium:?} rows {rows} {} {} {}",
                if egress_only { "poll_egress" } else { "poll" },
                if frames.is_empty() {
                    "sent nothing"
                } else {
                    "sent"
                },
                if due.is_some() {
                    "wakes later"
                } else {
                    "no wake"
                },
            );
            *arms.entry(arm).or_default() += 1;
            if let Some(listener) = &mut h.listener {
                while let Ok(Some(s)) = h.net.accept(listener) {
                    h.streams.push(s);
                }
            }
            for s in &h.streams {
                let mut out = [0; 4096];
                let _ = h.net.tcp_mut(s).recv(&mut out);
            }
            sent.extend(frames.into_iter().map(|frame| (who, frame)));
        }
        // The link: one millisecond of delay, and some frames lost.
        for (who, frame) in sent {
            if loss.below(6) != 0 {
                hosts[1 - who].link.rx.borrow_mut().push_back(frame);
            }
        }
    }
}

#[test]
fn poll_end_nothing_is_due_at_the_time_of_a_poll_that_was_refused_no_frame() {
    let mut arms = Arms::new();
    for medium in [Medium::Ethernet, Medium::Ip] {
        for rows in [1, 4] {
            for seed in 1..=12 {
                life(seed, medium, rows, &mut arms);
            }
        }
    }
    println!("{arms:#?}");
    for medium in ["Ethernet", "Ip"] {
        for rows in [1, 4] {
            for call in ["poll", "poll_egress"] {
                let arm = format!("{medium} rows {rows} {call} sent wakes later");
                assert!(arms.contains_key(&arm), "no run of: {arm}");
            }
        }
    }
}
