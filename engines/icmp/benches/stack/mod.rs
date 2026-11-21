//! The stacks both benchmarks run: Fictionet's IP over the network's packet
//! pool and heap memory made before timing, smoltcp 0.14.0's `Interface`
//! over a device that holds one packet, and the packets they take. The
//! same stacks as `engines/ip/benches/stack/mod.rs`: a crate reads only its own
//! folder.

use etherparse::{IpNumber, PacketBuilder};
use fictionet_engine_ip::{Config, Heap, Ip, List, Local4, Prefix6, Set256};
use fictionet_interface_packets::{AddressReport, AddressRequest, FromIp, ToIp};
use fictionet_packets::{Handle, Pool, Slot};
use smoltcp::iface::{Config as InterfaceConfig, Interface, SocketHandle, SocketSet};
use smoltcp::phy::{ChecksumCapabilities, Device, DeviceCapabilities, Medium, RxToken, TxToken};
use smoltcp::socket::{icmp, raw};
use smoltcp::time::Instant;
use smoltcp::wire::{HardwareAddress, IpAddress, IpCidr, IpProtocol, IpVersion};

pub const HOST4: [u8; 4] = [10, 0, 0, 1];
pub const PEER4: [u8; 4] = [10, 0, 0, 2];
pub const HOST6: [u8; 16] = [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];
pub const PEER6: [u8; 16] = [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2];
pub const EXPERIMENT: u8 = 253;
/// Data sizes: small, and one an IPv6 packet carries whole within 1280 octets,
/// the limit of a node without Path MTU Discovery (RFC 8201 1).
pub const SIZES: [usize; 2] = [64, 1200];

pub fn data(len: usize) -> Vec<u8> {
    (0..len).map(|i| ((i * 7 + 3) % 256) as u8).collect()
}

pub fn leak<T>(value: T) -> &'static mut T {
    Box::leak(Box::new(value))
}

// ---------------------------------------------------------------------------
// Fictionet.

pub type Packet<'p> = Handle<'p, 'static>;
pub type Packets = &'static Pool<'static, &'static [Slot<'static>]>;

pub type Engine = Ip<Heap<Packets>>;

/// A pool of 2048 slots of 4096 octets, made once per row.
pub fn pool() -> Packets {
    let slots: &'static [Slot<'static>] = Box::leak((0..2048).map(|_| Slot::empty()).collect());
    let memory: &'static mut [u8] = Box::leak(vec![0u8; 2048 * 4096].into_boxed_slice());
    leak(Pool::new(slots, memory, 4096))
}

pub fn engine(packets: Packets) -> Engine {
    let mut local4 = List::<Local4>::EMPTY;
    local4.items[0] = Local4 {
        address: u32::from_be_bytes(HOST4),
        mask: 0xffff_ff00,
    };
    local4.len = 1;
    let mut own6 = List::<u128>::EMPTY;
    own6.items[0] = u128::from_be_bytes(HOST6);
    own6.len = 1;
    let mut on_link6 = List::<Prefix6>::EMPTY;
    on_link6.items[0] = Prefix6 {
        prefix: u128::from_be_bytes(HOST6),
        bits: 64,
    };
    on_link6.len = 1;
    let config = Config {
        local4,
        broadcast4: List::<u32>::EMPTY,
        groups4: List::<u32>::EMPTY,
        own6,
        anycast6: List::<u128>::EMPTY,
        groups6: List::<u128>::EMPTY,
        on_link6,
        gateways4: List::<u32>::EMPTY,
        gateways6: List::<u128>::EMPTY,
        upper4: Set256::EMPTY.with(6).with(17).with(EXPERIMENT),
        upper6: Set256::EMPTY.with(6).with(17).with(EXPERIMENT),
        known_option6: Set256::EMPTY,
        mtu4: 1500,
        mtu6: 1500,
        emtu4: 65535,
        emtu6: 65535,
        timeout4: 60000,
        mdl_beyond_minute: 60000,
        default_ttl: 64,
        default_hop_limit: 64,
        error_rate: 100,
        error_burst: 16,
        probe_interval: 600_000,
        unreachable6: true,
        discover4: false,
        discover6: false,
        pmtu_age: None,
        table_key: 0x1234_5678,
        id_seed: [5; 32],
    };
    let tables = Heap::tables(packets, 64, 256, 64);
    let mut ip = Engine::new(config, 0, tables).expect("a valid configuration");
    while let Some(item) = ip.take_down() {
        if let FromIp::Address(AddressRequest::Install { address, .. }) = item {
            ip.from_link(ToIp::Address(AddressReport::Assigned(address)));
        }
    }
    ip
}

/// A copy of `octets` in a packet of the pool, as a link hands it on.
pub fn packet(packets: Packets, octets: &[u8]) -> Packet<'static> {
    let mut p = packets.take(octets.len()).expect("a free slot");
    p.as_mut().copy_from_slice(octets);
    p
}

/// The datagram IP gave the link, copied into `out` as a device writes it;
/// its length.
#[inline(never)]
pub fn transmit(ip: &mut Engine, out: &mut [u8]) -> usize {
    let mut len = 0;
    while let Some(item) = ip.take_down() {
        if let FromIp::Send(f) = item {
            let bytes = f.bytes.as_ref();
            out[..bytes.len()].copy_from_slice(bytes);
            len = bytes.len();
        }
    }
    len
}

// ---------------------------------------------------------------------------
// smoltcp.

/// A device that holds at most one arriving packet and writes the packet
/// sent into a buffer it keeps, so neither direction allocates.
pub struct Wire {
    pub arriving: Option<&'static [u8]>,
    pub sent: Vec<u8>,
}

pub struct Rx(pub &'static [u8]);

impl RxToken for Rx {
    fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
        f(self.0)
    }
}

pub struct Tx<'a>(pub &'a mut Vec<u8>);

impl TxToken for Tx<'_> {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
        self.0.resize(len, 0);
        f(&mut self.0[..len])
    }
}

impl Device for Wire {
    type RxToken<'a> = Rx;
    type TxToken<'a> = Tx<'a>;
    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = Medium::Ip;
        caps.max_transmission_unit = 1500;
        caps.checksum = ChecksumCapabilities::default();
        caps
    }
    fn receive(&mut self, _: Instant) -> Option<(Rx, Tx<'_>)> {
        let packet = self.arriving.take()?;
        Some((Rx(packet), Tx(&mut self.sent)))
    }
    fn transmit(&mut self, _: Instant) -> Option<Tx<'_>> {
        Some(Tx(&mut self.sent))
    }
}

pub struct Smol {
    /// The clock, in milliseconds.
    pub now: i64,
    pub iface: Interface,
    pub sockets: SocketSet<'static>,
    pub raw4: SocketHandle,
    pub raw6: SocketHandle,
    pub icmp: SocketHandle,
    pub wire: Wire,
}

pub fn smol() -> Smol {
    let mut wire = Wire {
        arriving: None,
        sent: Vec::with_capacity(4096),
    };
    let mut config = InterfaceConfig::new(HardwareAddress::Ip);
    config.random_seed = 1;
    let mut iface = Interface::new(config, &mut wire, Instant::from_millis(0));
    iface.update_ip_addrs(|addresses| {
        addresses
            .push(IpCidr::new(IpAddress::Ipv4(HOST4.into()), 24))
            .unwrap();
        addresses
            .push(IpCidr::new(IpAddress::Ipv6(HOST6.into()), 64))
            .unwrap();
    });
    let raw = |version| {
        let buffer = || raw::PacketBuffer::new(vec![raw::PacketMetadata::EMPTY; 4], vec![0; 4096]);
        raw::Socket::new(
            Some(version),
            Some(IpProtocol::Unknown(EXPERIMENT)),
            buffer(),
            buffer(),
        )
    };
    let buffer = || icmp::PacketBuffer::new(vec![icmp::PacketMetadata::EMPTY; 4], vec![0; 4096]);
    let mut socket = icmp::Socket::new(buffer(), buffer());
    socket.bind(icmp::Endpoint::Ident(1)).expect("bound");
    let mut sockets = SocketSet::new(Vec::new());
    let raw4 = sockets.add(raw(IpVersion::Ipv4));
    let raw6 = sockets.add(raw(IpVersion::Ipv6));
    let icmp = sockets.add(socket);
    Smol {
        now: 0,
        iface,
        sockets,
        raw4,
        raw6,
        icmp,
        wire,
    }
}

#[inline(never)]
pub fn smol_receive(s: &mut Smol, packet: &'static [u8], ipv6: bool) -> (usize, u8) {
    s.wire.arriving = Some(packet);
    s.iface
        .poll(Instant::from_millis(0), &mut s.wire, &mut s.sockets);
    let handle = if ipv6 { s.raw6 } else { s.raw4 };
    let socket = s.sockets.get_mut::<raw::Socket<'_>>(handle);
    let whole = socket.recv().expect("delivered");
    let header = if ipv6 { 40 } else { 20 };
    (whole.len() - header, whole[header])
}

#[inline(never)]
pub fn smol_echo(s: &mut Smol, packet: &'static [u8]) -> usize {
    s.now += 2;
    s.wire.arriving = Some(packet);
    s.iface
        .poll(Instant::from_millis(s.now), &mut s.wire, &mut s.sockets);
    s.wire.sent.len()
}

#[inline(never)]
pub fn smol_send(s: &mut Smol, message: &[u8], ipv6: bool) -> usize {
    let to = if ipv6 {
        IpAddress::Ipv6(PEER6.into())
    } else {
        IpAddress::Ipv4(PEER4.into())
    };
    s.now += 2;
    let socket = s.sockets.get_mut::<icmp::Socket<'_>>(s.icmp);
    socket.send_slice(message, to).expect("room to send");
    s.iface
        .poll(Instant::from_millis(s.now), &mut s.wire, &mut s.sockets);
    s.wire.sent.len()
}

#[inline(never)]
pub fn smol_reassemble(s: &mut Smol, first: &'static [u8], second: &'static [u8]) -> usize {
    s.wire.arriving = Some(first);
    s.iface
        .poll(Instant::from_millis(0), &mut s.wire, &mut s.sockets);
    s.wire.arriving = Some(second);
    s.iface
        .poll(Instant::from_millis(0), &mut s.wire, &mut s.sockets);
    let socket = s.sockets.get_mut::<raw::Socket<'_>>(s.raw4);
    socket.recv().expect("delivered").len() - 20
}

// ---------------------------------------------------------------------------
// The packets.

pub fn experiment4(payload: &[u8]) -> &'static [u8] {
    let mut out = Vec::new();
    PacketBuilder::ipv4(PEER4, HOST4, 64)
        .write(&mut out, IpNumber(EXPERIMENT), payload)
        .unwrap();
    Box::leak(out.into_boxed_slice())
}

pub fn experiment6(payload: &[u8]) -> &'static [u8] {
    let mut out = Vec::new();
    PacketBuilder::ipv6(PEER6, HOST6, 64)
        .write(&mut out, IpNumber(EXPERIMENT), payload)
        .unwrap();
    Box::leak(out.into_boxed_slice())
}

pub fn echo_request(ipv6: bool) -> &'static [u8] {
    let mut out = Vec::new();
    if ipv6 {
        PacketBuilder::ipv6(PEER6, HOST6, 64)
            .icmpv6_echo_request(1, 2)
            .write(&mut out, &data(56))
            .unwrap();
    } else {
        PacketBuilder::ipv4(PEER4, HOST4, 64)
            .icmpv4_echo_request(1, 2)
            .write(&mut out, &data(56))
            .unwrap();
    }
    Box::leak(out.into_boxed_slice())
}

/// An ICMP Echo Request message of `size` data octets, as an application
/// hands smoltcp's ICMP socket.
pub fn echo_message(size: usize, ipv6: bool) -> Vec<u8> {
    let mut m = vec![if ipv6 { 128 } else { 8 }, 0, 0, 0, 0, 1, 0, 2];
    m.extend_from_slice(&data(size));
    if !ipv6 {
        let sum = fictionet_codec::checksum::internet(&m);
        m[2..4].copy_from_slice(&sum.to_be_bytes());
    }
    m
}

/// The two fragments of a datagram of 2800 data octets of protocol 253.
pub fn two_fragments() -> (&'static [u8], &'static [u8]) {
    let whole = experiment4(&data(2800));
    let mut parts = Vec::new();
    for (at, end, more) in [(0usize, 1480usize, true), (1480, 2800, false)] {
        let mut p = whole[..20].to_vec();
        p.extend_from_slice(&whole[20 + at..20 + end]);
        let total = p.len() as u16;
        p[2..4].copy_from_slice(&total.to_be_bytes());
        p[4..6].copy_from_slice(&7u16.to_be_bytes());
        let flags = (if more { 0x2000 } else { 0 }) | (at / 8) as u16;
        p[6..8].copy_from_slice(&flags.to_be_bytes());
        p[10] = 0;
        p[11] = 0;
        let sum = fictionet_codec::checksum::internet(&p[..20]);
        p[10..12].copy_from_slice(&sum.to_be_bytes());
        parts.push(&*Box::leak(p.into_boxed_slice()));
    }
    (parts[0], parts[1])
}
