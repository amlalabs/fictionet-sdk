//! The two routers compared: Fictionet's, on a clock of its own, and Linux's,
//! in a guest. Each has two Ethernet links and the same addresses and routes.

use std::collections::VecDeque;
use std::io;
use std::net::IpAddr;
use std::time::{Duration, Instant as Clock};

use fictionet_core::{DadSource, NdSource};
use fictionet_difftest_guest::{GUEST_MAC, GUEST_MAC1};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr};
use fictionet_net::{LinkSources, Route};
use fictionet_router::{OwnedRouter, Port, Slot};

use crate::vm::{Vm, VmConfig};

/// The routers' Ethernet address on each link.
pub const STATIONS: [[u8; 6]; 2] = [GUEST_MAC, GUEST_MAC1];
/// The largest IP packet of each link.
pub const MTUS: [usize; 2] = [1500, 1280];

/// The routers' addresses on each link, with their prefix lengths.
const ADDRESSES: [[(&str, u8); 3]; 2] = [
    [
        ("10.0.0.2", 24),
        ("fd00::2", 64),
        ("fe80::5054:ff:fe12:3402", 64),
    ],
    [
        ("10.1.0.2", 24),
        ("fd00:1::2", 64),
        ("fe80::5054:ff:fe12:3403", 64),
    ],
];

/// The routes: a prefix, the link, and the router there. The third and fourth
/// go by routers on the first link, the fifth and sixth by one that never
/// answers.
const ROUTES: [(&str, u8, usize, &str); 6] = [
    ("10.2.0.0", 16, 1, "10.1.0.9"),
    ("fd00:2::", 48, 1, "fd00:1::9"),
    ("10.3.0.0", 16, 0, "10.0.0.7"),
    ("fd00:3::", 48, 0, "fe80::7"),
    ("10.4.0.0", 16, 1, "10.1.0.201"),
    ("fd00:4::", 48, 1, "fd00:1::c9"),
];

/// The settings that make a Linux host a router that follows source routes, as
/// RFC 1812 section 5.3.13.4 has a router do unless told otherwise, and that
/// take its limits on how many errors and redirects it sends off, so that each
/// packet of a run gets its answer.
const SETTINGS: [(&str, &str); 12] = [
    ("net/ipv4/ip_forward", "1"),
    ("net/ipv6/conf/all/forwarding", "1"),
    ("net/ipv4/conf/all/accept_source_route", "1"),
    ("net/ipv4/icmp_ratelimit", "0"),
    ("net/ipv4/icmp_msgs_per_sec", "1000000"),
    ("net/ipv4/icmp_msgs_burst", "1000000"),
    ("net/ipv6/icmp/ratelimit", "0"),
    ("net/ipv4/route/redirect_load", "0"),
    ("net/ipv4/route/redirect_number", "1000000"),
    ("net/ipv4/route/redirect_silence", "0"),
    ("net/ipv4/route/error_cost", "0"),
    ("net/ipv4/conf/all/log_martians", "0"),
];

/// A frame that a router sent.
#[derive(Debug, Clone)]
pub struct Sent {
    pub at_ms: u64,
    pub port: usize,
    pub frame: Vec<u8>,
}

/// A router between two links.
pub trait Machine {
    /// The time now.
    fn now_ms(&self) -> u64;
    /// Gives it a frame on a link.
    fn give(&mut self, port: usize, frame: &[u8]);
    /// The next frame it sends before `until_ms`.
    fn next(&mut self, until_ms: u64) -> Option<Sent>;
    /// Time enough for its limits on errors to refill, where they are on.
    fn rest(&mut self);
}

/// A device in memory.
struct Wire {
    mtu: usize,
    received: VecDeque<Vec<u8>>,
    sent: Vec<Vec<u8>>,
    writing: Vec<u8>,
}

impl Device for Wire {
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ethernet,
            max_transmission_unit: self.mtu + 14,
            ..DeviceCapabilities::default()
        }
    }

    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.received.front().map(Vec::as_slice)
    }

    fn release(&mut self) {
        self.received.pop_front();
    }

    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.writing = vec![0; len];
        Some(&mut self.writing)
    }

    fn send(&mut self) {
        self.sent.push(std::mem::take(&mut self.writing));
    }
}

/// Fictionet's router.
pub struct Ours {
    router: OwnedRouter<Wire>,
    now_ms: u64,
    /// What it sent that was not looked at yet.
    sent: VecDeque<Sent>,
}

fn address(text: &str) -> IpAddress {
    match text.parse() {
        Ok(IpAddr::V4(ip)) => IpAddress::Ipv4(ip.octets().into()),
        Ok(IpAddr::V6(ip)) => IpAddress::Ipv6(ip.octets().into()),
        Err(_) => unreachable!("an address of this file"),
    }
}

impl Ours {
    /// The router at time zero, `seed` its randomness.
    pub fn new(seed: u8) -> Self {
        let port = |at: usize| {
            let cidrs =
                ADDRESSES[at].map(|(ip, len)| IpCidr::new(address(ip), len).expect("a prefix"));
            let wire = Wire {
                mtu: MTUS[at],
                received: VecDeque::new(),
                sent: Vec::new(),
                writing: Vec::new(),
            };
            let random = LinkSources {
                nd: NdSource::new([seed; 32]),
                dad: DadSource::new([seed ^ 1; 32]),
            };
            let station = HardwareAddress::Ethernet(EthernetAddress(STATIONS[at]));
            Port::new(wire, station, random, &cidrs).expect("a port")
        };
        let route = |&(to, len, port, via): &(&str, u8, usize, &str)| {
            let route = Route {
                cidr: IpCidr::new(address(to), len).expect("a prefix"),
                via_router: address(via),
                preferred_until: None,
                expires_at: None,
            };
            (port, route)
        };
        let router = OwnedRouter::new(
            vec![port(0), port(1)],
            ROUTES.iter().map(route).collect(),
            (),
            vec![Slot::EMPTY; 64],
        );
        Self {
            router: router.expect("a router"),
            now_ms: 0,
            sent: VecDeque::new(),
        }
    }
}

impl Machine for Ours {
    fn now_ms(&self) -> u64 {
        self.now_ms
    }

    fn give(&mut self, port: usize, frame: &[u8]) {
        if let Some(wire) = self.router.device_mut(port) {
            wire.received.push_back(frame.to_vec());
        }
    }

    fn next(&mut self, until_ms: u64) -> Option<Sent> {
        loop {
            if let Some(sent) = self.sent.pop_front() {
                return Some(sent);
            }
            let at_ms = self.now_ms;
            let now = Instant::from_millis(at_ms as i64);
            self.router.poll(now);
            for port in 0..2 {
                let frames = self.router.device_mut(port)?.sent.drain(..);
                self.sent
                    .extend(frames.map(|frame| Sent { at_ms, port, frame }));
            }
            if !self.sent.is_empty() {
                continue;
            }
            let wake = self.router.poll_at(now);
            if wake == Some(now) {
                continue;
            }
            if self.now_ms >= until_ms {
                return None;
            }
            let wake = wake.map_or(until_ms, |at| at.total_millis() as u64);
            self.now_ms = wake.clamp(self.now_ms + 1, until_ms);
        }
    }

    /// Also for the tests of its neighbors, which hold its few places for them.
    fn rest(&mut self) {
        self.now_ms += 10_000;
    }
}

/// Linux's router.
pub struct Linux {
    vm: Vm,
    start: Clock,
}

impl Linux {
    /// Boots a guest and makes it a router.
    pub fn boot(config: &VmConfig) -> io::Result<Self> {
        let mut vm = Vm::boot(config)?;
        let mut commands: Vec<String> = SETTINGS
            .iter()
            .map(|(key, value)| format!("sysctl key={key} value={value}"))
            .collect();
        // The guest gives the first link its addresses, and the kernel each
        // link its link-local one.
        for (ip, prefix) in &ADDRESSES[1][..2] {
            commands.push(format!("address dev=eth1 ip={ip} prefix={prefix}"));
        }
        commands.push(format!("mtu dev=eth1 value={}", MTUS[1]));
        for (to, prefix, port, via) in ROUTES {
            commands.push(format!(
                "route dev=eth{port} to={to} prefix={prefix} via={via}"
            ));
        }
        for command in commands {
            let answer = vm.run(&command, Duration::from_secs(10));
            if answer.as_deref() != Some("") {
                return Err(io::Error::other(format!("{command}: {answer:?}")));
            }
        }
        Ok(Self {
            vm,
            start: Clock::now(),
        })
    }

    /// The release of its kernel.
    pub fn release(&self) -> &str {
        self.vm.release()
    }
}

impl Machine for Linux {
    fn now_ms(&self) -> u64 {
        self.start.elapsed().as_millis() as u64
    }

    fn give(&mut self, port: usize, frame: &[u8]) {
        // The guest's card takes no frame that is shorter.
        let mut frame = frame.to_vec();
        frame.resize(frame.len().max(60), 0);
        if port == 0 {
            self.vm.send_frame(&frame);
        } else {
            self.vm.send_second_frame(&frame);
        }
    }

    fn next(&mut self, until_ms: u64) -> Option<Sent> {
        const LOOK: Duration = Duration::from_micros(50);
        loop {
            let frame = self.vm.recv_frame(Duration::ZERO).map(|frame| (0, frame));
            let frame = frame.or_else(|| self.vm.recv_second_frame(LOOK).map(|f| (1, f)));
            let at_ms = self.now_ms();
            if let Some((port, frame)) = frame {
                return Some(Sent { at_ms, port, frame });
            }
            if at_ms >= until_ms {
                return None;
            }
        }
    }

    fn rest(&mut self) {}
}
