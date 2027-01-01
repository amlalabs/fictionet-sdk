//! A network of two hosts for tests that run the same interface twice: `a` is
//! both copies ([`Copies`]), `b` a plain stack that answers it, over a wire that
//! drops, cuts and reorders what a [`Shape`] says.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

extern crate std;

use std::string::String;
use std::{format, vec, vec::Vec};

use fictionet_core::Address;
use fictionet_core::layer::{Layer, Pulled, Takes};
use fictionet_interface_datagrams_with_ports::{SendRequest, ToUdp};
use fictionet_interface_streams::tcp::{TcpBound, TcpHostAnswer, TcpHostCall, TcpName};
use fictionet_layer_ip::{Cidr4, Cidr6, NO_CIDR4, NO_CIDR6};
use fictionet_layer_link::Medium as LinkMedium;
use fictionet_layer_tcp::Tcp;
use fictionet_layer_udp::{Addresses, Udp};

use super::egress;
use super::harness::{self, Datagrams, Streams, Up, fold, mac, v4, v6};
use crate::{HostStack, IFACE_MAX_ADDR_COUNT, Routing};
use core::time::Duration;

const BUF: usize = 8192;
pub const ROWS: usize = 2;
pub const UDP_PORT: u16 = 5000;

/// The TCP layer of a node.
pub fn tcp(last: u8) -> Tcp<Streams> {
    harness::tcp(ROWS, BUF, last)
}

/// The UDP layer of a node.
pub fn udp(last: u8) -> Udp<Datagrams> {
    harness::udp(4, v4(last), v6(last), last)
}

/// The addresses a node is configured with: `10.0.0.<last>/24` and, when
/// `ipv6`, `fd00::<last>/64`.
pub fn addresses(
    last: u8,
    ipv6: bool,
) -> (
    [Cidr4; IFACE_MAX_ADDR_COUNT],
    [Cidr6; IFACE_MAX_ADDR_COUNT],
    usize,
) {
    let mut a4 = [NO_CIDR4; IFACE_MAX_ADDR_COUNT];
    a4[0] = Cidr4 {
        address: v4(last),
        prefix: 24,
    };
    let mut a6 = [NO_CIDR6; IFACE_MAX_ADDR_COUNT];
    a6[0] = Cidr6 {
        address: v6(last),
        prefix: 64,
    };
    (a4, a6, usize::from(ipv6))
}

/// The routing a node is configured with: an IPv4 default gateway at
/// `10.0.0.254` (no host answers there) and no static route.
pub fn routing() -> Routing {
    Routing {
        gateway4: v4(254),
        ..Routing::NONE
    }
}

/// `Stack::is_complete_short_eth`: a whole Ethernet II frame shorter than
/// the 60-octet minimum, by its inner length.
pub fn complete_short_eth(frame: &[u8]) -> bool {
    let len = frame.len();
    if !(fictionet_layer_link::HEADER..fictionet_layer_link::MIN_FRAME).contains(&len) {
        return false;
    }
    let outer = u16::from_be_bytes([frame[12], frame[13]]);
    let (etype, start) = if outer == 0x8100 {
        if len < 18 {
            return false;
        }
        (u16::from_be_bytes([frame[16], frame[17]]), 18)
    } else {
        (outer, 14)
    };
    match etype {
        0x0806 => {
            if len < start + 8 {
                return false;
            }
            let hlen = frame[start + 4] as usize;
            let plen = frame[start + 5] as usize;
            hlen > 0 && plen > 0 && len >= start + 8 + 2 * hlen + 2 * plen
        }
        0x0800 => {
            if len < start + 20 {
                return false;
            }
            let total = u16::from_be_bytes([frame[start + 2], frame[start + 3]]) as usize;
            total >= 20 && len >= start + total
        }
        0x86dd => {
            if len < start + 40 {
                return false;
            }
            let payload = u16::from_be_bytes([frame[start + 4], frame[start + 5]]) as usize;
            (payload > 0 || frame[start + 6] != 0) && len >= start + 40 + payload
        }
        _ => false,
    }
}

/// Every read `net` makes of the stack, and the transports' state.
#[derive(Debug, PartialEq, Eq)]
pub struct Reads {
    pub last_now: u64,
    pub config_gen: u64,
    pub sources: (u32, u128),
    pub addresses: Addresses,
    pub sizes: (usize, usize),
    pub payload_max: (u32, u32),
    pub path_mtu: Vec<u32>,
    pub reassembly_timeout: Duration,
    pub any_ip: bool,
    pub receive_limit: usize,
    pub link_owed: bool,
    pub needs_link_drain: bool,
    pub needs_ip_drain: bool,
    pub tcp_first: bool,
    pub lower_wake: u64,
    pub next_poll_ms: Option<u64>,
    pub has_group4: bool,
    pub udp_max_sizes: Vec<(usize, usize)>,
    pub tcp_wake: u64,
    pub udp_wake: u64,
    pub tcp: Vec<String>,
    pub tcp_readable: Vec<usize>,
    pub udp_rx: usize,
    /// Where the octets of each datagram to send lie, and how many they are.
    pub udp_tx: Vec<(usize, usize)>,
    pub udp_send_error: String,
    pub udp_chosen: usize,
    pub udp_deferred_at: u64,
}

pub fn destinations() -> [Address; 5] {
    [
        Address::v4(v4(2)),
        Address::v4(v4(9)),
        Address::v4(0x0808_0808),
        Address::v6(v6(2)),
        Address::v6(0x2001_0db8 << 96 | 9),
    ]
}

pub fn transport_reads(tcp: &Tcp<Streams>, udp: &Udp<Datagrams>, r: &mut Reads) {
    r.tcp_wake = Layer::wake(tcp);
    r.udp_wake = Layer::wake(udp);
    for row in 0..ROWS {
        for generation in 0..8 {
            let name = TcpName { row, generation };
            if let Some(status) = tcp.status(name) {
                r.tcp.push(format!("{name:?} {status:?}"));
                let (a, b) = tcp.readable(name);
                r.tcp_readable.push(a.len() + b.len());
            }
        }
    }
    r.udp_rx = udp.rows[0].rx.len;
    let tx = &udp.rows[0].tx;
    r.udp_tx = (0..tx.len)
        .filter_map(|i| tx.at(i))
        .map(|m| (m.offset, m.len))
        .collect();
    r.udp_send_error = format!("{:?}", udp.send_error);
    r.udp_chosen = udp.chosen;
    r.udp_deferred_at = udp.deferred_at;
}

/// How many calls and frames were compared.
#[derive(Default, Debug)]
pub struct Counts {
    /// Frames written, by the call that wrote them and the frame's kind.
    pub seen: std::collections::BTreeMap<String, u64>,
    pub calls: u64,
    pub frames_out: u64,
    pub frames_in: u64,
    pub octets_out: u64,
    pub emits: u64,
    pub retries: u64,
    pub drains: u64,
    pub fast_eth: u64,
    pub short_eth: u64,
    pub deliver_ip: u64,
}

impl Counts {
    /// Adds what another world counted.
    pub fn add(&mut self, c: &Self) {
        for (k, v) in &c.seen {
            *self.seen.entry(k.clone()).or_default() += v;
        }
        self.calls += c.calls;
        self.frames_out += c.frames_out;
        self.frames_in += c.frames_in;
        self.octets_out += c.octets_out;
        self.emits += c.emits;
        self.retries += c.retries;
        self.drains += c.drains;
        self.fast_eth += c.fast_eth;
        self.short_eth += c.short_eth;
        self.deliver_ip += c.deliver_ip;
    }
}

/// What a frame carries: ARP, or the IP version and protocol (and the
/// ICMP type).
pub fn frame_kind(f: &[u8], ethernet: bool) -> String {
    let (etype, ip) = if ethernet {
        if f.len() < 14 {
            return "runt".into();
        }
        (u16::from_be_bytes([f[12], f[13]]), &f[14..])
    } else {
        (0, f)
    };
    if etype == 0x0806 {
        return "arp".into();
    }
    match ip.first().map(|b| b >> 4) {
        Some(4) if ip.len() >= 21 => match ip[9] {
            1 => format!("v4 icmp {}", ip[20]),
            p => format!("v4 {p}"),
        },
        Some(6) if ip.len() >= 41 => match ip[6] {
            58 => format!("v6 icmp {}", ip[40]),
            p => format!("v6 {p}"),
        },
        _ => "other".into(),
    }
}

/// One interface twice, given the same inputs: every call is made on both
/// copies and compared.
pub trait Copies {
    /// Both copies at `10.0.0.1`, configured. `tag` names the world in panics.
    fn new(shape: Shape, start: u64, tag: String) -> Self;
    /// `frame` arrives, by the entrance `entrance` picks.
    fn deliver(&mut self, frame: &[u8], entrance: u8);
    /// One poll at `raw`: the frames sent.
    fn poll(&mut self, raw: u64) -> Vec<Vec<u8>>;
    /// The TCP of one copy.
    fn tcp(&self) -> &Tcp<Streams>;
    /// The same API call on both copies' transports, which must answer the
    /// same.
    fn api<T: std::fmt::Debug + PartialEq>(
        &mut self,
        call: impl Fn(&mut Tcp<Streams>, &mut Udp<Datagrams>, u64) -> T,
    ) -> T;
}

/// A plain stack with its transports.
pub struct Peer {
    pub stack: HostStack,
    pub up: Up,
}

impl Peer {
    pub fn new(shape: Shape, last: u8, start: u64) -> Self {
        let mut stack = harness::stack_at(shape.medium, last, shape.mtu, start);
        let (a4, a6, n6) = addresses(last, shape.ipv6);
        assert!(stack.configure(&a4, 1, &a6, n6, &routing()));
        Self {
            stack,
            up: egress::upper(tcp(last), udp(last), shape.mtu as u32, UDP_PORT),
        }
    }

    pub fn poll(&mut self, raw: u64) -> Vec<Vec<u8>> {
        egress::poll(&mut self.stack, &mut self.up, raw, 0)
    }

    pub fn deliver(&mut self, frame: &[u8]) {
        self.stack.deliver_frame(&mut self.up, frame);
        let _ = self.stack.pull(&mut self.up);
    }
}

/// A deterministic stream of numbers (splitmix64).
pub struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    fn chance(&mut self, percent: u64) -> bool {
        self.below(100) < percent
    }
}

/// What a case varies.
#[derive(Clone, Copy, Debug)]
pub struct Shape {
    pub medium: LinkMedium,
    pub mtu: usize,
    pub ipv6: bool,
    /// Percent of frames each way the wire drops.
    pub drop: u64,
    /// Percent of `a`'s incoming frames cut to their inner length
    /// (Ethernet: a short complete frame) or to a runt.
    pub cut: u64,
    /// Whether the peer is unplugged for a stretch (address resolution
    /// fails and TCP gives up on the peer).
    pub unplug: bool,
}

pub struct World<T> {
    pub a: T,
    pub b: Peer,
    pub now: u64,
    pub rng: Rng,
    pub shape: Shape,
    pub unplugged: bool,
    pub names_a: Vec<TcpName>,
    pub names_b: [Option<TcpName>; ROWS],
}

pub fn ipv4_header(
    source: u32,
    destination: u32,
    protocol: u8,
    total: usize,
    id: u16,
    fragment: u16,
) -> Vec<u8> {
    let mut h = vec![0u8; 20];
    h[0] = 0x45;
    h[2..4].copy_from_slice(&(total as u16).to_be_bytes());
    h[4..6].copy_from_slice(&id.to_be_bytes());
    h[6..8].copy_from_slice(&fragment.to_be_bytes());
    h[8] = 64;
    h[9] = protocol;
    h[12..16].copy_from_slice(&source.to_be_bytes());
    h[16..20].copy_from_slice(&destination.to_be_bytes());
    let sum = fold(0, &h);
    h[10..12].copy_from_slice(&sum.to_be_bytes());
    h
}

impl<T: Copies> World<T> {
    pub fn new(shape: Shape, seed: u64) -> Self {
        let start = 1000 + seed * 7;
        Self {
            a: T::new(shape, start, format!("{shape:?} seed {seed}")),
            b: Peer::new(shape, 2, start),
            now: start,
            rng: Rng(seed.wrapping_mul(0x2545_f491_4f6c_dd1d) ^ 0x1234),
            shape,
            unplugged: false,
            names_a: Vec::new(),
            names_b: [None; ROWS],
        }
    }

    fn ethernet(&self) -> bool {
        matches!(self.shape.medium, LinkMedium::Ethernet)
    }

    /// `frame` as it would come to `a` from `b` with an Ethernet header
    /// when the medium has one.
    pub fn framed(&self, packet: Vec<u8>, ethertype: [u8; 2]) -> Vec<u8> {
        if self.ethernet() {
            let mut f = Vec::with_capacity(14 + packet.len());
            f.extend_from_slice(&mac(1));
            f.extend_from_slice(&mac(2));
            f.extend_from_slice(&ethertype);
            f.extend_from_slice(&packet);
            if f.len() < 60 {
                f.resize(60, 0);
            }
            f
        } else {
            packet
        }
    }

    /// What reaches `a`: possibly cut short.
    pub fn deliver_to_a(&mut self, frame: &[u8]) {
        let mut frame = frame.to_vec();
        if self.rng.chance(self.shape.cut) {
            if self.ethernet() && frame.len() >= 34 && frame[12..14] == [0x08, 0x00] {
                let inner = u16::from_be_bytes([frame[16], frame[17]]) as usize;
                if self.rng.chance(50) && 14 + inner < frame.len() {
                    frame.truncate(14 + inner);
                } else {
                    frame.truncate(14 + self.rng.below(30) as usize);
                }
            } else if !frame.is_empty() {
                let keep = self.rng.below(frame.len() as u64) as usize;
                frame.truncate(keep);
            }
        }
        let entrance = self.rng.below(2) as u8;
        self.a.deliver(&frame, entrance);
    }

    /// Both nodes polled at the world's clock, their frames carried until
    /// the wire is quiet or `rounds` rounds pass.
    pub fn settle(&mut self, rounds: usize) {
        for round in 0..rounds {
            let raw_a = if self.rng.chance(10) {
                self.now.saturating_sub(self.rng.below(50))
            } else {
                self.now
            };
            let from_a = self.a.poll(raw_a);
            let from_b = self.b.poll(self.now);
            if from_a.is_empty() && from_b.is_empty() && round > 0 {
                return;
            }
            for f in &from_a {
                if !self.unplugged && !self.rng.chance(self.shape.drop) {
                    self.b.deliver(f);
                }
            }
            let mut from_b = from_b;
            if from_b.len() > 1 && self.rng.chance(10) {
                from_b.swap(0, 1);
            }
            for f in &from_b {
                if !self.unplugged && !self.rng.chance(self.shape.drop) {
                    self.deliver_to_a(f);
                }
            }
        }
    }

    pub fn established_a(&self) -> Vec<TcpName> {
        self.names_a
            .iter()
            .copied()
            .filter(|n| self.a.tcp().status(*n).is_some())
            .collect()
    }

    pub fn random_action(&mut self) {
        let ipv6 = self.shape.ipv6 && self.shape.mtu >= 1280;
        match self.rng.below(18) {
            16 | 17 => {
                // TCP's reports pulled by the user, as `net`'s sockets do.
                let _ = self.a.api(|tcp, _, now| {
                    let mut seen = 0u32;
                    while let Pulled::Up(_) = Takes::pull(&mut *tcp, now) {
                        seen += 1;
                    }
                    seen
                });
            }
            0 | 1 => {
                // An active OPEN from a to b, on either family.
                let row = self.rng.below(ROWS as u64) as usize;
                let six = ipv6 && self.rng.chance(40);
                let (la, ra) = if six {
                    (Address::v6(v6(1)), Address::v6(v6(2)))
                } else {
                    (Address::v4(v4(1)), Address::v4(v4(2)))
                };
                let port = 40000 + self.rng.below(1000) as u16;
                let rp = if self.rng.chance(70) { 80 } else { 81 };
                let answer = self.a.api(move |tcp, _udp, now| {
                    tcp.host_call(
                        now,
                        TcpHostCall::OpenActive {
                            row,
                            local_address: la,
                            local_port: port,
                            remote_address: ra,
                            remote_port: rp,
                        },
                    )
                });
                if let TcpHostAnswer::Named(name) = answer {
                    self.names_a.push(name);
                }
            }
            2 => {
                // An active OPEN to a host that is not there.
                let row = self.rng.below(ROWS as u64) as usize;
                let ra = if self.rng.chance(50) {
                    v4(9)
                } else {
                    0x0808_0808
                };
                let answer = self.a.api(move |tcp, _udp, now| {
                    tcp.host_call(
                        now,
                        TcpHostCall::OpenActive {
                            row,
                            local_address: Address::v4(v4(1)),
                            local_port: 41000,
                            remote_address: Address::v4(ra),
                            remote_port: 80,
                        },
                    )
                });
                if let TcpHostAnswer::Named(name) = answer {
                    self.names_a.push(name);
                }
            }
            3..=5 => {
                // SEND on a connection a holds.
                let names = self.established_a();
                if let Some(&name) = names.get(self.rng.below(names.len().max(1) as u64) as usize) {
                    let len = 1 + self.rng.below(3000) as usize;
                    let fill = self.rng.below(256) as u8;
                    let _ = self.a.api(move |tcp, _udp, now| {
                        let Some((first, _)) = tcp.send_room(name) else {
                            return None;
                        };
                        let n = len.min(first.len());
                        first[..n].fill(fill);
                        if n == 0 {
                            return None;
                        }
                        Some(tcp.host_call(
                            now,
                            TcpHostCall::SendWritten {
                                name,
                                count: n,
                                urgent: false,
                            },
                        ))
                    });
                }
            }
            6 => {
                // RECEIVE on a connection a holds.
                let names = self.established_a();
                if let Some(&name) = names.get(self.rng.below(names.len().max(1) as u64) as usize) {
                    let _ = self.a.api(move |tcp, _udp, now| {
                        let (x, y) = tcp.readable(name);
                        let n = x.len() + y.len();
                        if n == 0 {
                            return None;
                        }
                        Some(tcp.host_call(now, TcpHostCall::ReceiveRead { name, count: n }))
                    });
                }
            }
            7 => {
                // CLOSE or ABORT.
                let names = self.established_a();
                if let Some(&name) = names.get(self.rng.below(names.len().max(1) as u64) as usize) {
                    let abort = self.rng.chance(30);
                    let _ = self.a.api(move |tcp, _udp, now| {
                        tcp.host_call(
                            now,
                            if abort {
                                TcpHostCall::Abort { name }
                            } else {
                                TcpHostCall::Close { name }
                            },
                        )
                    });
                }
            }
            8 | 9 => {
                // A UDP datagram from a.
                let destination = match self.rng.below(5) {
                    0 if ipv6 => Address::v6(v6(2)),
                    1 => Address::v4(v4(9)),
                    2 if ipv6 => Address::v6(v6(9)),
                    3 => Address::v4(0xffff_ffff),
                    _ => Address::v4(v4(2)),
                };
                let len = if self.rng.chance(20) {
                    1400 + self.rng.below(200) as usize
                } else {
                    1 + self.rng.below(600) as usize
                };
                let data = vec![0x33; len];
                let _ = self.a.api(move |_tcp, udp, now| {
                    let mut scratch = [0u8; 16];
                    udp.call(
                        now,
                        ToUdp::Send(SendRequest {
                            src_port: UDP_PORT,
                            source: None,
                            destination,
                            dst_port: UDP_PORT,
                            data: &data,
                            options: &[],
                            ttl: None,
                            tos: None,
                            dont_fragment: false,
                            checksum_off: false,
                        }),
                        &mut scratch,
                    )
                    .map(|x| format!("{x:?}"))
                });
            }
            10 => {
                // The UDP socket's queue read by the user.
                let _ = self.a.api(|_, udp, now| {
                    let mut scratch = [0u8; 2048];
                    udp.call(now, ToUdp::Receive(0), &mut scratch)
                        .map(|x| format!("{x:?}"))
                });
            }
            11 => {
                // b sends UDP to a.
                let len = 1 + self.rng.below(1200) as usize;
                let data = vec![0x44; len];
                let mut scratch = [0u8; 16];
                let destination = if ipv6 && self.rng.chance(40) {
                    Address::v6(v6(1))
                } else {
                    Address::v4(v4(1))
                };
                let _ = self.b.up.udp.udp.call(
                    self.now,
                    ToUdp::Send(SendRequest {
                        src_port: UDP_PORT,
                        source: None,
                        destination,
                        dst_port: if self.rng.chance(80) { UDP_PORT } else { 9 },
                        data: &data,
                        options: &[],
                        ttl: None,
                        tos: None,
                        dont_fragment: false,
                        checksum_off: false,
                    }),
                    &mut scratch,
                );
            }
            12 => self.inject_icmp(),
            13 => self.inject_fragment(),
            14 => {
                // b sends on its connections.
                for name in self.names_b.into_iter().flatten() {
                    if let Some((first, _)) = self.b.up.tcp.host.send_room(name) {
                        let n = first.len().min(1 + self.rng.below(2000) as usize);
                        if n > 0 {
                            first[..n].fill(0x55);
                            let _ = self.b.up.tcp.host.host_call(
                                self.now,
                                TcpHostCall::SendWritten {
                                    name,
                                    count: n,
                                    urgent: false,
                                },
                            );
                        }
                    }
                }
            }
            _ => {
                // b reads what came.
                for name in self.names_b.into_iter().flatten() {
                    let (x, y) = self.b.up.tcp.host.readable(name);
                    let n = x.len() + y.len();
                    if n > 0 {
                        let _ = self
                            .b
                            .up
                            .tcp
                            .host
                            .host_call(self.now, TcpHostCall::ReceiveRead { name, count: n });
                    }
                }
            }
        }
    }

    /// ICMP to a: an Echo Request, a Fragmentation Needed about a UDP
    /// datagram a sent or about a TCP segment, a datagram of a protocol
    /// neither transport takes, or a Destination Unreachable.
    pub fn inject_icmp(&mut self) {
        let kind = self.rng.below(4);
        let packet = match kind {
            0 => {
                let mut icmp = vec![8, 0, 0, 0, 0, 7, 0, 1];
                icmp.extend_from_slice(&vec![0x61; self.rng.below(200) as usize]);
                let sum = fold(0, &icmp);
                icmp[2..4].copy_from_slice(&sum.to_be_bytes());
                let mut p = ipv4_header(v4(2), v4(1), 1, 20 + icmp.len(), 1, 0);
                p.extend_from_slice(&icmp);
                p
            }
            1 | 2 => {
                let (protocol, sport, dport) = if kind == 1 {
                    (17, UDP_PORT, UDP_PORT)
                } else {
                    (6, 40000 + self.rng.below(1000) as u16, 80)
                };
                let mut quote = ipv4_header(v4(1), v4(2), protocol, 1400, 9, 0x4000);
                quote.extend_from_slice(&sport.to_be_bytes());
                quote.extend_from_slice(&dport.to_be_bytes());
                quote.extend_from_slice(&[0, 0, 0, 1]);
                let mtu = [576u16, 1000, 1280, 1400][self.rng.below(4) as usize];
                let mut icmp = vec![3, 4, 0, 0, 0, 0];
                icmp.extend_from_slice(&mtu.to_be_bytes());
                icmp.extend_from_slice(&quote);
                let sum = fold(0, &icmp);
                icmp[2..4].copy_from_slice(&sum.to_be_bytes());
                let mut p = ipv4_header(v4(2), v4(1), 1, 20 + icmp.len(), 2, 0);
                p.extend_from_slice(&icmp);
                p
            }
            _ => {
                let mut p = ipv4_header(v4(2), v4(1), 132, 28, 3, 0);
                p.extend_from_slice(&[0; 8]);
                p
            }
        };
        let f = self.framed(packet, [0x08, 0x00]);
        self.deliver_to_a(&f);
    }

    /// One or both fragments of a UDP datagram to a's socket.
    pub fn inject_fragment(&mut self) {
        let payload_len = 600usize;
        let mut udp = Vec::new();
        udp.extend_from_slice(&UDP_PORT.to_be_bytes());
        udp.extend_from_slice(&UDP_PORT.to_be_bytes());
        udp.extend_from_slice(&((8 + payload_len) as u16).to_be_bytes());
        udp.extend_from_slice(&[0, 0]);
        udp.extend_from_slice(&vec![0x77; payload_len]);
        let id = self.rng.below(65536) as u16;
        let cut = 400;
        let mut first = ipv4_header(v4(2), v4(1), 17, 20 + cut, id, 0x2000);
        first.extend_from_slice(&udp[..cut]);
        let mut second = ipv4_header(v4(2), v4(1), 17, 20 + udp.len() - cut, id, (cut / 8) as u16);
        second.extend_from_slice(&udp[cut..]);
        let both = self.rng.chance(70);
        let f1 = self.framed(first, [0x08, 0x00]);
        let f2 = self.framed(second, [0x08, 0x00]);
        if self.rng.chance(50) {
            self.deliver_to_a(&f1);
            if both {
                self.deliver_to_a(&f2);
            }
        } else {
            self.deliver_to_a(&f2);
            if both {
                self.deliver_to_a(&f1);
            }
        }
    }

    /// b listens again on every row whose connection is gone.
    pub fn listen_b(&mut self) {
        for row in 0..ROWS {
            if self.names_b[row].is_some_and(|n| self.b.up.tcp.host.status(n).is_some()) {
                continue;
            }
            if let TcpHostAnswer::Named(name) = self.b.up.tcp.host.host_call(
                self.now,
                TcpHostCall::OpenPassive {
                    row,
                    local_port: 80,
                    bound: TcpBound::Any,
                },
            ) {
                self.names_b[row] = Some(name);
            }
        }
    }

    pub fn run(&mut self, steps: usize) {
        self.listen_b();
        self.settle(50);
        for step in 0..steps {
            if self.shape.unplug && step % 120 == 40 {
                self.unplugged = true;
            }
            if self.shape.unplug && step % 120 == 100 {
                self.unplugged = false;
            }
            while let Pulled::Up(_) = Takes::pull(&mut self.b.up.tcp.host, self.now) {}
            self.listen_b();
            for _ in 0..1 + self.rng.below(3) {
                self.random_action();
            }
            self.now += match self.rng.below(10) {
                0 => 0,
                1..=5 => 1 + self.rng.below(20),
                6..=7 => 100 + self.rng.below(900),
                8 => 1000 + self.rng.below(5000),
                _ => 10_000 + self.rng.below(60_000),
            };
            self.settle(20);
        }
    }
}
