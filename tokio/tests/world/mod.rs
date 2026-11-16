//! A small world for tests: hosts joined by one wire with a fixed delay.
//! The wire carries each host's TCP segments and UDP datagrams to the host
//! their destination address names, and keeps a list of every packet sent.

#![allow(dead_code)]

use fictionet_core::{Piece, SM, Source, Stream, Time};
use fictionet_engines::{
    tcp::{self, Limits, Settings, Tcp},
    udp::{self, Udp},
};
use fictionet_tokio::{Handle, Runtime};
use smoltcp::{socket::tcp::Socket, time::Duration};
use std::{
    collections::VecDeque,
    net::{IpAddr, Ipv4Addr},
};

/// The TCP engine's random seeds, drawn from a seeded stream.
pub struct Seeds(Stream);

impl Source<u64> for Seeds {
    fn next(&mut self) -> Option<u64> {
        Some(self.0.random_u64())
    }
}

pub type Host = Runtime<Vec<u8>, Seeds, Socket<'static>, 1>;

/// The one UDP port every test host has.
pub const UDP_PORT: u16 = 7;

enum Packet {
    Tcp(tcp::Segment<Vec<u8>>),
    Udp(udp::Datagram<Vec<u8>>),
}

struct Flight {
    arrives: Time,
    to: usize,
    packet: Packet,
}

/// One packet as the wire saw it: when, from which host, and its bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sent {
    pub at: u64,
    pub from: usize,
    pub bytes: Vec<u8>,
}

pub struct World {
    hosts: Vec<(Ipv4Addr, Host)>,
    flying: VecDeque<Flight>,
    delay: u64,
    pub now: Time,
    pub sent: Vec<Sent>,
}

/// The flights that have reached one host, as that host's input.
struct Arrived<'a> {
    flying: &'a mut VecDeque<Flight>,
    to: usize,
    now: Time,
    tcp: bool,
}

impl Arrived<'_> {
    fn land(&mut self) -> Option<Packet> {
        let at = self.flying.iter().position(|flight| {
            flight.to == self.to
                && flight.arrives <= self.now
                && matches!(flight.packet, Packet::Tcp(_)) == self.tcp
        })?;
        Some(self.flying.remove(at)?.packet)
    }
}

impl Source<tcp::Segment<Vec<u8>>> for Arrived<'_> {
    fn next(&mut self) -> Option<tcp::Segment<Vec<u8>>> {
        match self.land()? {
            Packet::Tcp(segment) => Some(segment),
            Packet::Udp(_) => None,
        }
    }
}

impl Source<udp::IpInput<Vec<u8>>> for Arrived<'_> {
    fn next(&mut self) -> Option<udp::IpInput<Vec<u8>>> {
        match self.land()? {
            Packet::Udp(datagram) => Some(udp::IpInput::Datagram(datagram)),
            Packet::Tcp(_) => None,
        }
    }
}

impl World {
    /// A world whose wire takes `delay` microseconds.
    pub fn new(delay: u64) -> Self {
        Self {
            hosts: Vec::new(),
            flying: VecDeque::new(),
            delay,
            now: Time(0),
            sent: Vec::new(),
        }
    }

    /// Adds a host and returns the handle its tasks use.
    pub fn host(&mut self, address: Ipv4Addr, seed: u8) -> Result<Handle, &'static str> {
        let limits = Limits {
            half_open: 64,
            connections: 64,
            pending_timeout: Duration::from_micros(3_000_000),
            mtu: 1500,
        };
        let tcp = Tcp::new(IpAddr::V4(address), Seeds(Stream::new([seed; 32])), limits)
            .ok_or("tcp engine")?;
        let udp = Udp::new([UDP_PORT], true);
        let host = Host::new(IpAddr::V4(address), tcp, udp, Settings::default());
        let handle = host.handle();
        self.hosts.push((address, host));
        Ok(handle)
    }

    fn index(&self, address: [u8; 4]) -> Option<usize> {
        self.hosts
            .iter()
            .position(|(host, _)| host.octets() == address)
    }

    /// Steps every host until none has anything to do at `self.now`.
    /// Returns the earliest time a host or a flight wants.
    pub fn settle(&mut self) -> Option<Time> {
        let now = self.now;
        loop {
            let mut wants: Option<Time> = None;
            let mut sent = false;
            for from in 0..self.hosts.len() {
                let mut flights = Vec::new();
                let Some((_, host)) = self.hosts.get_mut(from) else {
                    continue;
                };
                let mut arrived = Arrived {
                    flying: &mut self.flying,
                    to: from,
                    now,
                    tcp: true,
                };
                let tcp = SM::<tcp::Segment<Vec<u8>>>::step(host, now, &mut arrived);
                arrived.tcp = false;
                let udp = SM::<udp::IpInput<Vec<u8>>>::step(host, now, &mut arrived);
                wants = [wants, tcp, udp].into_iter().flatten().min();
                while let Some(segment) = Source::<tcp::Segment<Vec<u8>>>::next(host) {
                    let bytes = segment.bytes.as_ref();
                    if let Some(to) = bytes
                        .get(16..20)
                        .and_then(|to| <[u8; 4]>::try_from(to).ok())
                    {
                        flights.push((to, bytes.to_vec(), Packet::Tcp(segment)));
                    }
                }
                while let Some(output) = Source::<udp::IpOutput<Vec<u8>>>::next(host) {
                    if let udp::IpOutput::Send {
                        source,
                        destination,
                        header,
                        payload,
                    } = output
                    {
                        let mut bytes = header.to_vec();
                        bytes.extend_from_slice(payload.as_ref());
                        let datagram = udp::Datagram {
                            source,
                            destination,
                            bytes: Piece::new(bytes.clone()),
                            reply_allowed: true,
                        };
                        flights.push((destination, bytes, Packet::Udp(datagram)));
                    }
                }
                for (to, bytes, packet) in flights {
                    sent = true;
                    self.sent.push(Sent {
                        at: now.0,
                        from,
                        bytes,
                    });
                    if let Some(to) = self.index(to) {
                        self.flying.push_back(Flight {
                            arrives: Time(now.0.saturating_add(self.delay)),
                            to,
                            packet,
                        });
                    }
                }
            }
            if !sent && !wants.is_some_and(|at| at <= now) {
                let flight = self.flying.iter().map(|flight| flight.arrives).min();
                return [wants, flight].into_iter().flatten().min();
            }
        }
    }

    /// Runs the world, jumping the clock from one wanted time to the next,
    /// until `done` says so. False if the world went idle first.
    pub fn run(&mut self, mut done: impl FnMut() -> bool) -> bool {
        loop {
            let wants = self.settle();
            if done() {
                return true;
            }
            match wants {
                Some(at) if at > self.now => self.now = at,
                _ => return false,
            }
        }
    }
}
