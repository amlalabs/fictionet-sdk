//! What a change of the addresses or routes leaves as it was, through the
//! public `Net` on Ethernet, on memory the network owns and memory it
//! borrows: the addresses still configured (`held`), the ICMP messages owed
//! (`owed`), the ARP replies queued (`arp`), the datagrams of a closed socket (`closed`), and the path MTU
//! and Redirect learned (`learned`). And where the host sends from an
//! address it only takes in under `any_ip` (`taken`), and when a segment
//! refused below goes (`way_back`), both also on bare IP. And
//! the network of an address not tested yet, or a duplicate (`untested`).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::{Cell, RefCell};
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_core::{DadSource, Ipv4IdKey, IsnKey, NdSource, PortSource, UdpPortSource};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr};
use fictionet_net::{Config, Limits, Net, OwnedNet, net_storage};
use fictionet_net::{LinkSources, Route, memory::SocketArenas};

use fictionet_stack::sockets::{TcpMemory, UdpMemory};

mod arp;
mod closed;
mod held;
mod learned;
mod owed;
mod taken;
mod untested;
mod way_back;

type Frames = Rc<RefCell<VecDeque<Vec<u8>>>>;

/// The host's end of a link, which can stop taking frames. Outside it every
/// frame has an Ethernet header; with `bare` the host sees IP packets.
#[derive(Clone, Default)]
struct Wire {
    bare: bool,
    rx: Frames,
    tx: Frames,
    full: Rc<Cell<bool>>,
    frame: Vec<u8>,
}

impl Wire {
    fn on(bare: bool) -> Self {
        Self {
            bare,
            ..Self::default()
        }
    }

    /// The settings of a host on this link.
    fn config(&self) -> Config {
        if self.bare {
            config_at(HardwareAddress::Ip, OWN)
        } else {
            config(OWN)
        }
    }
}

impl Device for Wire {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.frame = self.rx.borrow_mut().pop_front()?;
        if self.bare {
            self.frame.drain(..14);
        }
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        if self.full.get() {
            return None;
        }
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        let mut frame = core::mem::take(&mut self.frame);
        if self.bare {
            let kind = if frame[0] >> 4 == 4 {
                [8, 0]
            } else {
                [0x86, 0xdd]
            };
            let mut whole = [&[0; 12][..], &kind].concat();
            whole.append(&mut frame);
            frame = whole;
        }
        self.tx.borrow_mut().push_back(frame);
    }
    fn capabilities(&self) -> DeviceCapabilities {
        let (medium, max_transmission_unit) = if self.bare {
            (Medium::Ip, 1500)
        } else {
            (Medium::Ethernet, 1514)
        };
        DeviceCapabilities {
            medium,
            max_transmission_unit,
            ..DeviceCapabilities::default()
        }
    }
}

const LIMITS: Limits = Limits::new().tcp(2, 8192, 8192).udp(2, 16, 8192);
net_storage!(ram, LIMITS);

/// Runs `$test(host, ...)` on a host that owns its memory and on one that
/// borrows it.
macro_rules! both {
    ($test:ident($($arg:expr),*)) => {{
        $test(super::Host::owned(), $($arg),*);
        let mut buffers = super::ram::Buffers::new();
        let mut rows = super::ram::Rows::new();
        $test(super::Host::borrowed(rows.storage(&mut buffers)), $($arg),*);
    }};
}
use both;

/// [`both`], on Ethernet and then on bare IP.
macro_rules! both_on_each_link {
    ($test:ident($($arg:expr),*)) => {{
        for bare in [false, true] {
            $test(super::Host::owned_on(bare), $($arg),*);
            let mut buffers = super::ram::Buffers::new();
            let mut rows = super::ram::Rows::new();
            let arenas = rows.storage(&mut buffers);
            $test(super::Host::borrowed_on(arenas, bare), $($arg),*);
        }
    }};
}
use both_on_each_link;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Family {
    V4,
    V6,
}
use Family::{V4, V6};

/// The host's address, the peer's, and the two routers', by last octet.
const OWN: u8 = 1;
const PEER: u8 = 2;
const R1: u8 = 0xfe;
const R2: u8 = 0xfd;

const fn mac(last: u8) -> [u8; 6] {
    [2, 0, 0, 0, 0, last]
}

/// The on-link address that ends in `last`.
fn near(family: Family, last: u8) -> IpAddress {
    match family {
        V4 => IpAddress::v4(10, 0, 0, last),
        V6 => IpAddress::v6(0x2001, 0xdb8, 0, 0, 0, 0, 0, last.into()),
    }
}

/// An address past the routers.
fn far(family: Family) -> IpAddress {
    match family {
        V4 => IpAddress::v4(20, 0, 0, 9),
        V6 => IpAddress::v6(0x2001, 0xdb9, 0, 0, 0, 0, 0, 9),
    }
}

fn cidr(family: Family, last: u8) -> IpCidr {
    let prefix = if family == V4 { 24 } else { 64 };
    IpCidr::new(near(family, last), prefix).unwrap()
}

/// The route to the network of [`far`] through `router`.
fn route(family: Family, router: u8) -> Route {
    let prefix = if family == V4 { 8 } else { 32 };
    Route {
        cidr: IpCidr::new(far(family), prefix).unwrap(),
        via_router: near(family, router),
        preferred_until: None,
        expires_at: None,
    }
}

/// The default route through `router`.
fn default_route(family: Family, router: u8) -> Route {
    match near(family, router) {
        IpAddress::Ipv4(a) => Route::new_ipv4_gateway(a),
        IpAddress::Ipv6(a) => Route::new_ipv6_gateway(a),
    }
}

/// The Internet checksum of `b` (RFC 1071).
fn sum(b: &[u8]) -> [u8; 2] {
    let mut s: u32 = b
        .chunks(2)
        .map(|c| u32::from(u16::from_be_bytes([c[0], *c.get(1).unwrap_or(&0)])))
        .sum();
    while s > 0xffff {
        s = (s & 0xffff) + (s >> 16);
    }
    (!(s as u16)).to_be_bytes()
}

fn octets(a: IpAddress) -> Vec<u8> {
    match a {
        IpAddress::Ipv4(a) => a.octets().to_vec(),
        IpAddress::Ipv6(a) => a.octets().to_vec(),
    }
}

const ICMP: u8 = 1;
const ICMP6: u8 = 58;
const UDP: u8 = 17;
const TCP: u8 = 6;

/// A frame to the host from the station `from`: `payload` of `protocol`
/// from `src` to `dst`, its checksum filled in.
fn frame(
    from: u8,
    (src, dst): (IpAddress, IpAddress),
    protocol: u8,
    hops: u8,
    mut payload: Vec<u8>,
) -> Vec<u8> {
    let len = payload.len() as u16;
    let mut covered = Vec::new();
    if protocol != ICMP {
        covered.extend(octets(src));
        covered.extend(octets(dst));
        covered.extend([0, 0, (len >> 8) as u8, len as u8, 0, 0, 0, protocol]);
    }
    covered.extend(&payload);
    let at = match protocol {
        UDP => 6,
        TCP => 16,
        _ => 2,
    };
    payload[at..at + 2].copy_from_slice(&sum(&covered));
    let mut f = mac(OWN).to_vec();
    f.extend(mac(from));
    match src {
        IpAddress::Ipv4(_) => {
            f.extend([8, 0]);
            let mut h = vec![0x45, 0];
            h.extend((20 + len).to_be_bytes());
            h.extend([0, 0, 0x40, 0, hops, protocol, 0, 0]);
            h.extend(octets(src));
            h.extend(octets(dst));
            let c = sum(&h);
            h[10..12].copy_from_slice(&c);
            f.extend(h);
        }
        IpAddress::Ipv6(_) => {
            f.extend([0x86, 0xdd, 0x60, 0, 0, 0]);
            f.extend(len.to_be_bytes());
            f.extend([protocol, hops]);
            f.extend(octets(src));
            f.extend(octets(dst));
        }
    }
    f.extend(payload);
    f
}

/// An Echo Request for the host's address `to`, its data `seq` again.
fn echo(family: Family, from: (u8, IpAddress), to: IpAddress, seq: u16) -> Vec<u8> {
    let [a, b] = seq.to_be_bytes();
    let (protocol, kind) = if family == V4 {
        (ICMP, 8)
    } else {
        (ICMP6, 128)
    };
    let m = vec![kind, 0, 0, 0, 0, 7, a, b, 1, 2, 3, 4];
    frame(from.0, (from.1, to), protocol, 64, m)
}

/// A datagram from port 5000 to `port` with the data `seq`.
fn datagram(from: (u8, IpAddress), to: IpAddress, port: u16, seq: u16) -> Vec<u8> {
    let mut m = 5000u16.to_be_bytes().to_vec();
    m.extend(port.to_be_bytes());
    m.extend([0, 10, 0, 0]);
    m.extend(seq.to_be_bytes());
    frame(from.0, (from.1, to), UDP, 64, m)
}

/// One IP packet the host sent: to which station, and what.
#[derive(Clone, Debug)]
struct Sent {
    station: u8,
    src: IpAddress,
    dst: IpAddress,
    protocol: u8,
    payload: Vec<u8>,
    packet: Vec<u8>,
}

impl Sent {
    /// Whether it is the ICMP message of type `v4` or `v6`.
    fn is_icmp(&self, v4: u8, v6: u8) -> bool {
        ((self.protocol == ICMP) & (self.payload[0] == v4))
            | ((self.protocol == ICMP6) & (self.payload[0] == v6))
    }
    fn is_echo_reply(&self) -> bool {
        self.is_icmp(0, 129)
    }
    fn seq(&self) -> u16 {
        u16::from_be_bytes([self.payload[6], self.payload[7]])
    }
    /// The address a duplicate test solicits (RFC 4862 section 5.4.2).
    fn tested(&self) -> Option<IpAddress> {
        let unspecified = self.src == IpAddress::v6(0, 0, 0, 0, 0, 0, 0, 0);
        (self.is_icmp(255, 135) & unspecified).then(|| {
            let target: [u8; 16] = self.payload[8..24].try_into().unwrap();
            IpAddress::Ipv6(target.into())
        })
    }
}

fn read(f: &[u8]) -> Option<Sent> {
    let p = &f[14..];
    let (src, dst, protocol, payload) = match [f[12], f[13]] {
        [8, 0] => {
            let a = |i: usize| IpAddress::v4(p[i], p[i + 1], p[i + 2], p[i + 3]);
            (a(12), a(16), p[9], p[20..].to_vec())
        }
        [0x86, 0xdd] => {
            let a = |i: usize| {
                let o: [u8; 16] = p[i..i + 16].try_into().unwrap();
                IpAddress::Ipv6(o.into())
            };
            // Behind a Hop-by-Hop Options header of eight octets, if any.
            let (protocol, at) = if p[6] == 0 { (p[40], 48) } else { (p[6], 40) };
            (a(8), a(24), protocol, p[at..].to_vec())
        }
        _ => return None,
    };
    Some(Sent {
        station: f[5],
        src,
        dst,
        protocol,
        payload,
        packet: p.to_vec(),
    })
}

/// The host under test, on a link with a peer and two routers the test
/// plays.
struct Host<TM: TcpMemory, UM: UdpMemory> {
    net: Net<TM, UM>,
    wire: Wire,
    now: i64,
    /// Whether the stations answer ARP and Neighbor Solicitations.
    answer: bool,
    /// A network that plays the peer, when the test needs one.
    peer: Option<(OwnedNet, Wire)>,
    sent: Vec<Sent>,
}

/// Settings with every source seeded from `last`, so a run repeats.
fn config(last: u8) -> Config {
    config_at(HardwareAddress::Ethernet(EthernetAddress(mac(last))), last)
}

fn config_at(address: HardwareAddress, last: u8) -> Config {
    Config::new(
        address,
        IsnKey::new([last; 32]),
        PortSource::new([last ^ 0x10; 32]),
        LinkSources {
            nd: NdSource::new([last ^ 0x20; 32]),
            dad: DadSource::new([last ^ 0x30; 32]),
        },
        Ipv4IdKey::new([6; 32]),
    )
    .udp_ports(UdpPortSource::new([last ^ 0x40; 32]))
}

impl Host<fictionet_net::memory::OwnedTcp, fictionet_net::memory::OwnedUdp<false>> {
    fn owned() -> Self {
        Self::owned_on(false)
    }

    fn owned_on(bare: bool) -> Self {
        let mut wire = Wire::on(bare);
        let net = Net::builder(wire.config())
            .limits(LIMITS)
            .build(&mut wire, Instant::ZERO)
            .unwrap();
        Self::on(net, wire)
    }
}

impl<'a> Host<fictionet_net::memory::BorrowTcp<'a>, fictionet_net::memory::BorrowUdp<'a, false>> {
    fn borrowed(arenas: SocketArenas<'a>) -> Self {
        Self::borrowed_on(arenas, false)
    }

    fn borrowed_on(arenas: SocketArenas<'a>, bare: bool) -> Self {
        let mut wire = Wire::on(bare);
        let net = Net::builder(wire.config())
            .limits(LIMITS)
            .build_in(arenas, &mut wire, Instant::ZERO)
            .unwrap();
        Self::on(net, wire)
    }
}

impl<TM: TcpMemory, UM: UdpMemory> Host<TM, UM> {
    fn on(net: Net<TM, UM>, wire: Wire) -> Self {
        Self {
            net,
            wire,
            now: 0,
            answer: true,
            peer: None,
            sent: Vec::new(),
        }
    }

    fn addresses(&mut self, list: &[IpCidr]) {
        self.net.set_ip_addrs(list).unwrap();
    }

    fn routes(&mut self, list: &[Route]) {
        self.net.set_routes(list).unwrap();
    }

    fn arrives(&self, frame: Vec<u8>) {
        self.wire.rx.borrow_mut().push_back(frame);
    }

    /// The station an ARP request or Neighbor Solicitation `f` asks for
    /// answers it.
    fn answers(&self, f: &[u8]) {
        let station =
            |last: u8| (last == R1) | (last == R2) | ((last == PEER) & self.peer.is_none());
        if (f[12..14] == [8, 6]) && (f[21] == 1) && station(f[41]) {
            let mut r = mac(OWN).to_vec();
            r.extend(mac(f[41]));
            r.extend([8, 6, 0, 1, 8, 0, 6, 4, 0, 2]);
            r.extend(mac(f[41]));
            r.extend(&f[38..42]);
            r.extend(&f[22..32]);
            self.arrives(r);
        }
        if let Some(s) = read(f)
            && s.is_icmp(255, 135)
            && s.tested().is_none()
            && station(s.payload[23])
        {
            let last = s.payload[23];
            // A router says that it is one (RFC 4861 section 4.4).
            let flags = if last == PEER { 0x60 } else { 0xe0 };
            let mut m = vec![136, 0, 0, 0, flags, 0, 0, 0];
            m.extend(&s.payload[8..24]);
            m.extend([2, 1]);
            m.extend(mac(last));
            self.arrives(frame(last, (near(V6, last), s.src), ICMP6, 255, m));
        }
    }

    /// One millisecond.
    fn step(&mut self) {
        self.now += 1;
        let now = Instant::from_millis(self.now);
        for _ in 0..4 {
            self.net.poll(now, &mut self.wire);
            let out: Vec<Vec<u8>> = self.wire.tx.borrow_mut().drain(..).collect();
            for f in out {
                if self.answer {
                    self.answers(&f);
                }
                self.sent.extend(read(&f));
                if let Some((_, wire)) = &self.peer {
                    wire.rx.borrow_mut().push_back(f);
                }
            }
            if let Some((net, wire)) = &mut self.peer {
                net.poll(now, wire);
                self.wire.rx.borrow_mut().append(&mut wire.tx.borrow_mut());
            }
        }
    }

    fn run(&mut self, ms: i64) {
        for _ in 0..ms {
            self.step();
        }
    }

    /// The addresses the host tested since `sent` was emptied.
    fn tested(&self) -> Vec<IpAddress> {
        self.sent.iter().filter_map(Sent::tested).collect()
    }
}
