//! Fictionet's IP against smoltcp 0.14.0's IP path, per packet, in one
//! binary.
//!
//! Both sides take and give whole IP packets with every checksum written
//! and checked. smoltcp runs its `Interface` (medium IP, MTU 1500, checksums
//! on) over a device that holds one packet and writes the packet sent into a
//! buffer it keeps. Fictionet's engine runs over the network's packet pool
//! (`fictionet-packets`) and memory made before timing, and the frame it
//! gives the link is assembled into the same kind of buffer, as a device
//! would. Neither side allocates once warm (`Bench::steady_state`).
//!
//! - `receive4`, `receive6`: one datagram of an upper-layer protocol neither
//!   stack's transports read (253, RFC 3692's experimentation number) is
//!   received and handed up: to Fictionet's upper side as a delivery, to a
//!   smoltcp raw socket, read out of it. The arriving packet is in a packet
//!   of the pool, as a link hands it on (making it is not counted).
//! - `send4`, `send6`: an Echo Request of `size` data octets is sent: by
//!   Fictionet's ICMP part through IP, by a smoltcp ICMP socket; the data is
//!   copied in on both sides (into the pool's packet, into the socket's
//!   buffer) and the packet sent ends in the device's buffer.
//! - `echo4`, `echo6`: an Echo Request of 56 data octets arrives and the
//!   reply leaves: Fictionet's IP, its ICMP part, and IP again; smoltcp's
//!   `Interface`, which answers Echo itself.
//! - `reassemble4`: a datagram of 2800 data octets arrives in two
//!   fragments and is handed up whole.
//!
//! Each send and echo call moves both stacks' clocks on by 2 ms: a
//! datagram sent without Don't Fragment takes an Identification, and RFC
//! 6864 4.3 lets a source give no more than 65536 to one tuple within an MDL,
//! which Fictionet keeps by waiting (`ids.rs`). At 2 ms a call the rows stay
//! below that rate.
//!
//! The instruction table after divan's is the number to compare.

use std::hint::black_box;

use divan::Bencher;
use etherparse::{IpNumber, PacketBuilder};
use fictionet_bench_support::Bench;
use fictionet_core::net::Address;

use fictionet_core::{Down, FromIter, SM, Source, Time, Up};
use fictionet_engine_icmp::{Ask, Config as IcmpConfig, Icmp};
use fictionet_engine_ip::{
    Config, Downward, Ids, Ip, List, Local4, Memory, Prefix6, Request, Row, Set256, Tables, Upward,
};
use fictionet_interface_datagrams::{LinkCast, Up as Item, Upward as Up_};
use fictionet_interface_packets::{AddressReport, AddressRequest, FromIp, IpInput, ToIp};
use fictionet_packets::{Handle, Pool, Slot};
use smoltcp::iface::{Config as InterfaceConfig, Interface, SocketHandle, SocketSet};
use smoltcp::phy::{ChecksumCapabilities, Device, DeviceCapabilities, Medium, RxToken, TxToken};
use smoltcp::socket::{icmp, raw};
use smoltcp::time::Instant;
use smoltcp::wire::{HardwareAddress, IpAddress, IpCidr, IpProtocol, IpVersion};

fn main() {
    println!(
        "sizes: up item {} B, link item {} B, request {} B, packet {} B",
        size_of::<Upward<Packet<'static>>>(),
        size_of::<Downward<Packet<'static>>>(),
        size_of::<Request<Packet<'static>>>(),
        size_of::<Packet<'static>>(),
    );
    fictionet_bench_support::main();
    parts();
}

/// Where Fictionet's echo4 time goes: instructions per call of each stage,
/// counted apart over the same packets. Printed for the board, not timed.
fn parts() {
    const CALLS: u64 = 10_000;
    let Some(counter) = fictionet_bench_support::Counter::open() else {
        return;
    };
    if std::env::var("IP_BENCH_PARTS").is_err() {
        return;
    }
    for ipv6 in [false, true] {
        parts_of(&counter, ipv6, CALLS);
    }
}

/// `parts` for one family.
fn parts_of(counter: &fictionet_bench_support::Counter, ipv6: bool, calls: u64) {
    let request = echo_request(ipv6);
    let packets = pool();
    let mut ip = engine(packets);
    let mut part = Icmp::new(IcmpConfig::NONE, 0);
    let mut out = vec![0u8; 4096];
    let mut stages = [0u64; 7];
    for _ in 0..calls {
        let p = std::cell::Cell::new(Some(packet(packets, request)));
        let mut count = |k: usize, f: &mut dyn FnMut()| {
            counter.reset();
            counter.enable();
            f();
            counter.disable();
            stages[k] += counter.read().instructions;
        };
        count(6, &mut || {
            let now = ip.now() + 2;
            ip.advance(now);
        });
        count(0, &mut || {
            let bytes = packet_take(&p);
            ip.from_link(ToIp::Packet(if ipv6 {
                IpInput::Ipv6 {
                    bytes,
                    multicast: false,
                }
            } else {
                IpInput::Ipv4 {
                    bytes,
                    link: LinkCast::Unicast,
                }
            }));
        });
        let mut item = None;
        count(1, &mut || item = ip.take_up());
        count(2, &mut || {
            let mut one = FromIter(item.take().map(Up).into_iter());
            let _ = SM::<Up<_>>::step(&mut part, Time(0), &mut one);
        });
        let mut r = None;
        count(3, &mut || {
            r = Source::<Down<Request<Packet<'static>>>>::next(&mut part)
        });
        count(4, &mut || {
            if let Some(Down(r)) = r.take() {
                ip.request(if ipv6 { 58 } else { 1 }, r);
            }
        });
        count(5, &mut || {
            let _ = transmit(&mut ip, &mut out);
            while let Some(item) = ip.take_up() {
                drop(item);
            }
        });
        drop(p);
    }
    let names = [
        "from_link",
        "take_up",
        "icmp step",
        "icmp next",
        "request",
        "transmit+result",
        "advance",
    ];
    let family = if ipv6 { "echo6" } else { "echo4" };
    for (name, total) in names.iter().zip(stages) {
        println!("  {family} part {name}: {:.1}", total as f64 / calls as f64);
    }
}

/// The packet itself, taken out of its cell for one use.
fn packet_take(p: &std::cell::Cell<Option<Packet<'static>>>) -> Packet<'static> {
    p.take().expect("one use")
}

const HOST4: [u8; 4] = [10, 0, 0, 1];
const PEER4: [u8; 4] = [10, 0, 0, 2];
const HOST6: [u8; 16] = [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];
const PEER6: [u8; 16] = [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2];
const EXPERIMENT: u8 = 253;
/// Data sizes: small, and one an IPv6 packet carries whole within 1280 octets,
/// the limit of a node without Path MTU Discovery (RFC 8201 1).
const SIZES: [usize; 2] = [64, 1200];

fn data(len: usize) -> Vec<u8> {
    (0..len).map(|i| ((i * 7 + 3) % 256) as u8).collect()
}

fn leak<T>(value: T) -> &'static mut T {
    Box::leak(Box::new(value))
}

// ---------------------------------------------------------------------------
// Fictionet.

type Packet<'p> = Handle<'p, 'static>;
type Packets = &'static Pool<'static, &'static [Slot<'static>]>;

struct Mem;

impl Memory for Mem {
    type Packet = Packet<'static>;
    type Up = Vec<Option<Upward<Packet<'static>>>>;
    type Down = Vec<Option<Downward<Packet<'static>>>>;
    type Reassemblies = Vec<Row<fictionet_engine_ip::Reassembly>>;
    type Fragments = Vec<Row<fictionet_engine_ip::Fragment<Packet<'static>>>>;
    type Routes = Vec<Row<fictionet_engine_ip::Route>>;
    type Paths = Vec<Row<fictionet_engine_ip::PathMtu>>;
    type Failed = Vec<Row<Address>>;
    type Ids = Vec<Ids>;
    type Sent = Vec<Option<fictionet_engine_ip::Sent<Packet<'static>>>>;
    type Buckets = Vec<usize>;
}

type Engine = Ip<Packets, Mem>;

/// A pool of 2048 slots of 4096 octets, made once per row.
fn pool() -> Packets {
    let slots: &'static [Slot<'static>] = Box::leak((0..2048).map(|_| Slot::empty()).collect());
    let memory: &'static mut [u8] = Box::leak(vec![0u8; 2048 * 4096].into_boxed_slice());
    leak(Pool::new(slots, memory, 4096))
}

fn rows<T>(n: usize) -> Vec<Row<T>> {
    (0..n).map(|_| Row::EMPTY).collect()
}

fn nones<T>(n: usize) -> Vec<Option<T>> {
    (0..n).map(|_| None).collect()
}

fn engine(packets: Packets) -> Engine {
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
    let tables = Tables {
        up: nones(64),
        down: nones(64),
        reassemblies: rows(16),
        reassembly_buckets: vec![0; 32],
        fragments: rows(256),
        routes: rows(64),
        route_buckets: vec![0; 64],
        paths: rows(64),
        path_buckets: vec![0; 64],
        failed: rows(8),
        ids: vec![Ids::FRESH; 64],
        sent: nones(64),
    };
    let mut ip = Engine::new(config, 0, packets, tables).expect("a valid configuration");
    while let Some(item) = ip.take_down() {
        if let FromIp::Address(AddressRequest::Install { address, .. }) = item {
            ip.from_link(ToIp::Address(AddressReport::Assigned(address)));
        }
    }
    ip
}

/// A copy of `octets` in a packet of the pool, as a link hands it on.
fn packet(packets: Packets, octets: &[u8]) -> Packet<'static> {
    let mut p = packets.take(octets.len()).expect("a free slot");
    p.as_mut().copy_from_slice(octets);
    p
}

/// The datagram IP gave the link, copied into `out` as a device writes it;
/// its length.
#[inline(never)]
fn transmit(ip: &mut Engine, out: &mut [u8]) -> usize {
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

#[inline(never)]
fn ours_receive(ip: &mut Engine, arriving: Packet<'static>, ipv6: bool) -> (usize, u8) {
    let input = if ipv6 {
        IpInput::Ipv6 {
            bytes: arriving,
            multicast: false,
        }
    } else {
        IpInput::Ipv4 {
            bytes: arriving,
            link: LinkCast::Unicast,
        }
    };
    ip.from_link(ToIp::Packet(input));
    match ip.take_up() {
        Some(Item::Upward(Up_::Transport { d, .. })) => {
            let bytes = d.received.datagram.bytes;
            let payload = &d.packet.as_ref()[bytes.start..bytes.end];
            (payload.len(), payload[0])
        }
        _ => panic!("delivered"),
    }
}

/// IP's items for the ICMP part go to it; its requests go to IP, stamped
/// with its number.
#[inline(always)]
fn icmp_turn(ip: &mut Engine, part: &mut Icmp<Packet<'static>>, number: u8) {
    while let Some(item) = ip.take_up() {
        let mut one = FromIter(core::iter::once(Up(item)));
        let _ = SM::<Up<_>>::step(part, Time(0), &mut one);
    }
    while let Some(Down(r)) = Source::<Down<Request<Packet<'static>>>>::next(part) {
        if ip.room_for_request(&r) {
            ip.request(number, r);
        }
    }
    // The send's result goes to the part, which has nothing to do with it.
    while let Some(item) = ip.take_up() {
        let mut one = FromIter(core::iter::once(Up(item)));
        let _ = SM::<Up<_>>::step(part, Time(0), &mut one);
    }
}

#[inline(never)]
fn ours_echo(
    ip: &mut Engine,
    part: &mut Icmp<Packet<'static>>,
    arriving: Packet<'static>,
    ipv6: bool,
    out: &mut [u8],
) -> usize {
    let input = if ipv6 {
        IpInput::Ipv6 {
            bytes: arriving,
            multicast: false,
        }
    } else {
        IpInput::Ipv4 {
            bytes: arriving,
            link: LinkCast::Unicast,
        }
    };
    let now = ip.now() + 2;
    ip.advance(now);
    ip.from_link(ToIp::Packet(input));
    icmp_turn(ip, part, if ipv6 { 58 } else { 1 });
    let len = transmit(ip, out);
    assert!(len > 0, "the reply went");
    len
}

#[inline(never)]
fn ours_send(
    ip: &mut Engine,
    part: &mut Icmp<Packet<'static>>,
    packets: Packets,
    payload: &[u8],
    ipv6: bool,
    out: &mut [u8],
) -> usize {
    let mut p = packets.take(8 + payload.len()).expect("a free slot");
    p.as_mut()[8..].copy_from_slice(payload);
    let (source, destination) = if ipv6 {
        (
            Address::V6(u128::from_be_bytes(HOST6)),
            Address::V6(u128::from_be_bytes(PEER6)),
        )
    } else {
        (
            Address::V4(u32::from_be_bytes(HOST4)),
            Address::V4(u32::from_be_bytes(PEER4)),
        )
    };
    let mut ask = FromIter(core::iter::once(Down(Ask::Echo {
        source,
        destination,
        identifier: 1,
        sequence: 2,
        packet: p,
    })));
    let now = ip.now() + 2;
    ip.advance(now);
    let _ = SM::<Down<Ask<Packet<'static>>>>::step(part, Time(now), &mut ask);
    icmp_turn(ip, part, if ipv6 { 58 } else { 1 });
    let len = transmit(ip, out);
    assert!(len > 0, "the request went");
    len
}

#[inline(never)]
fn ours_reassemble(ip: &mut Engine, first: Packet<'static>, second: Packet<'static>) -> usize {
    ip.from_link(ToIp::Packet(IpInput::Ipv4 {
        bytes: first,
        link: LinkCast::Unicast,
    }));
    ip.from_link(ToIp::Packet(IpInput::Ipv4 {
        bytes: second,
        link: LinkCast::Unicast,
    }));
    match ip.take_up() {
        Some(Item::Upward(Up_::Transport { d, .. })) => {
            d.received.datagram.bytes.end - d.received.datagram.bytes.start
        }
        _ => panic!("delivered"),
    }
}

// ---------------------------------------------------------------------------
// smoltcp.

/// A device that holds at most one arriving packet and writes the packet
/// sent into a buffer it keeps, so neither direction allocates.
struct Wire {
    arriving: Option<&'static [u8]>,
    sent: Vec<u8>,
}

struct Rx(&'static [u8]);

impl RxToken for Rx {
    fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
        f(self.0)
    }
}

struct Tx<'a>(&'a mut Vec<u8>);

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

struct Smol {
    /// The clock, in milliseconds.
    now: i64,
    iface: Interface,
    sockets: SocketSet<'static>,
    raw4: SocketHandle,
    raw6: SocketHandle,
    icmp: SocketHandle,
    wire: Wire,
}

fn smol() -> Smol {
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
fn smol_receive(s: &mut Smol, packet: &'static [u8], ipv6: bool) -> (usize, u8) {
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
fn smol_echo(s: &mut Smol, packet: &'static [u8]) -> usize {
    s.now += 2;
    s.wire.arriving = Some(packet);
    s.iface
        .poll(Instant::from_millis(s.now), &mut s.wire, &mut s.sockets);
    s.wire.sent.len()
}

#[inline(never)]
fn smol_send(s: &mut Smol, message: &[u8], ipv6: bool) -> usize {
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
fn smol_reassemble(s: &mut Smol, first: &'static [u8], second: &'static [u8]) -> usize {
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

fn experiment4(payload: &[u8]) -> &'static [u8] {
    let mut out = Vec::new();
    PacketBuilder::ipv4(PEER4, HOST4, 64)
        .write(&mut out, IpNumber(EXPERIMENT), payload)
        .unwrap();
    Box::leak(out.into_boxed_slice())
}

fn experiment6(payload: &[u8]) -> &'static [u8] {
    let mut out = Vec::new();
    PacketBuilder::ipv6(PEER6, HOST6, 64)
        .write(&mut out, IpNumber(EXPERIMENT), payload)
        .unwrap();
    Box::leak(out.into_boxed_slice())
}

fn echo_request(ipv6: bool) -> &'static [u8] {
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
fn echo_message(size: usize, ipv6: bool) -> Vec<u8> {
    let mut m = vec![if ipv6 { 128 } else { 8 }, 0, 0, 0, 0, 1, 0, 2];
    m.extend_from_slice(&data(size));
    if !ipv6 {
        let sum = fictionet_codec::checksum::internet(&m);
        m[2..4].copy_from_slice(&sum.to_be_bytes());
    }
    m
}

/// The two fragments of a datagram of 2800 data octets of protocol 253.
fn two_fragments() -> (&'static [u8], &'static [u8]) {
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

// ---------------------------------------------------------------------------
// The rows.

fn receive(bencher: Bencher<'_, '_>, size: usize, ipv6: bool, ours: bool) {
    let payload = data(size);
    let arriving = if ipv6 {
        experiment6(&payload)
    } else {
        experiment4(&payload)
    };
    let family = if ipv6 { "receive6" } else { "receive4" };
    if ours {
        let packets = pool();
        let mut ip = engine(packets);
        assert_eq!(
            ours_receive(&mut ip, packet(packets, arriving), ipv6),
            (size, payload[0])
        );
        Bench::new(bencher)
            .case(format!("{family} fictionet {size}"))
            .items(1)
            .steady_state()
            .run_with(
                || packet(packets, arriving),
                |p| ours_receive(&mut ip, p, ipv6),
            );
    } else {
        let mut s = smol();
        assert_eq!(smol_receive(&mut s, arriving, ipv6), (size, payload[0]));
        Bench::new(bencher)
            .case(format!("{family} smoltcp {size}"))
            .items(1)
            .steady_state()
            .run(|| smol_receive(&mut s, arriving, ipv6));
        assert!(s.wire.sent.is_empty(), "nothing was sent in reply");
    }
}

#[divan::bench(args = SIZES)]
fn receive4_fictionet(bencher: Bencher<'_, '_>, size: usize) {
    receive(bencher, size, false, true);
}

#[divan::bench(args = SIZES)]
fn receive4_smoltcp(bencher: Bencher<'_, '_>, size: usize) {
    receive(bencher, size, false, false);
}

#[divan::bench(args = SIZES)]
fn receive6_fictionet(bencher: Bencher<'_, '_>, size: usize) {
    receive(bencher, size, true, true);
}

#[divan::bench(args = SIZES)]
fn receive6_smoltcp(bencher: Bencher<'_, '_>, size: usize) {
    receive(bencher, size, true, false);
}

/// The reply both stacks send to the same request is the same packet but
/// for the IPv4 Identification, which each chooses (RFC 6864 4.1).
fn same_reply(a: &[u8], b: &[u8], ipv6: bool) {
    assert_eq!(a.len(), b.len());
    if ipv6 {
        assert_eq!(a, b);
    } else {
        assert_eq!(&a[..4], &b[..4]);
        assert_eq!(&a[8..10], &b[8..10]);
        assert_eq!(&a[12..], &b[12..]);
    }
}

fn echo(bencher: Bencher<'_, '_>, ipv6: bool, ours: bool) {
    let request = echo_request(ipv6);
    let family = if ipv6 { "echo6" } else { "echo4" };
    let mut s = smol();
    let theirs = smol_echo(&mut s, request);
    let reply = s.wire.sent[..theirs].to_vec();
    if ours {
        let packets = pool();
        let mut ip = engine(packets);
        let mut part = Icmp::new(IcmpConfig::NONE, 0);
        let mut out = vec![0u8; 4096];
        let len = ours_echo(&mut ip, &mut part, packet(packets, request), ipv6, &mut out);
        same_reply(&out[..len], &reply, ipv6);
        Bench::new(bencher)
            .case(format!("{family} fictionet 56"))
            .items(1)
            .steady_state()
            .run_with(
                || packet(packets, request),
                |p| ours_echo(&mut ip, &mut part, p, ipv6, &mut out),
            );
    } else {
        Bench::new(bencher)
            .case(format!("{family} smoltcp 56"))
            .items(1)
            .steady_state()
            .run(|| smol_echo(&mut s, request));
    }
}

#[divan::bench]
fn echo4_fictionet(bencher: Bencher<'_, '_>) {
    echo(bencher, false, true);
}

#[divan::bench]
fn echo4_smoltcp(bencher: Bencher<'_, '_>) {
    echo(bencher, false, false);
}

#[divan::bench]
fn echo6_fictionet(bencher: Bencher<'_, '_>) {
    echo(bencher, true, true);
}

#[divan::bench]
fn echo6_smoltcp(bencher: Bencher<'_, '_>) {
    echo(bencher, true, false);
}

fn send(bencher: Bencher<'_, '_>, size: usize, ipv6: bool, ours: bool) {
    let family = if ipv6 { "send6" } else { "send4" };
    let message = echo_message(size, ipv6);
    let mut s = smol();
    let theirs = smol_send(&mut s, &message, ipv6);
    let sent = s.wire.sent[..theirs].to_vec();
    if ours {
        let packets = pool();
        let mut ip = engine(packets);
        let mut part = Icmp::new(IcmpConfig::NONE, 0);
        let mut out = vec![0u8; 4096];
        let payload = data(size);
        let len = ours_send(&mut ip, &mut part, packets, &payload, ipv6, &mut out);
        same_reply(&out[..len], &sent, ipv6);
        Bench::new(bencher)
            .case(format!("{family} fictionet {size}"))
            .items(1)
            .steady_state()
            .run(|| ours_send(&mut ip, &mut part, packets, &payload, ipv6, &mut out));
    } else {
        Bench::new(bencher)
            .case(format!("{family} smoltcp {size}"))
            .items(1)
            .steady_state()
            .run(|| smol_send(&mut s, &message, ipv6));
    }
}

#[divan::bench(args = SIZES)]
fn send4_fictionet(bencher: Bencher<'_, '_>, size: usize) {
    send(bencher, size, false, true);
}

#[divan::bench(args = SIZES)]
fn send4_smoltcp(bencher: Bencher<'_, '_>, size: usize) {
    send(bencher, size, false, false);
}

#[divan::bench(args = SIZES)]
fn send6_fictionet(bencher: Bencher<'_, '_>, size: usize) {
    send(bencher, size, true, true);
}

#[divan::bench(args = SIZES)]
fn send6_smoltcp(bencher: Bencher<'_, '_>, size: usize) {
    send(bencher, size, true, false);
}

#[divan::bench]
fn reassemble4_fictionet(bencher: Bencher<'_, '_>) {
    let (first, second) = two_fragments();
    let packets = pool();
    let mut ip = engine(packets);
    assert_eq!(
        ours_reassemble(&mut ip, packet(packets, first), packet(packets, second)),
        2800
    );
    Bench::new(bencher)
        .case("reassemble4 fictionet 2800")
        .items(1)
        .steady_state()
        .run_with(
            || (packet(packets, first), packet(packets, second)),
            |(a, b)| ours_reassemble(&mut ip, a, b),
        );
}

#[divan::bench]
fn reassemble4_smoltcp(bencher: Bencher<'_, '_>) {
    let (first, second) = two_fragments();
    let mut s = smol();
    assert_eq!(smol_reassemble(&mut s, first, second), 2800);
    Bench::new(bencher)
        .case("reassemble4 smoltcp 2800")
        .items(1)
        .steady_state()
        .run(|| black_box(smol_reassemble(&mut s, first, second)));
}
