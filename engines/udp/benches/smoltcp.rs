//! Fictionet's UDP against smoltcp 0.14.0's UDP socket, per packet, in
//! one binary.
//!
//! Every row puts whole IPv4 packets, both checksums written and checked,
//! on each side. Fictionet reads and writes them with the workspace's IPv4
//! codec, which is what an IP layer does for UDP; smoltcp with its own
//! `Interface` (medium IP, MTU 1500, checksums on, a device that holds one
//! packet each way). Both sides' packets are buffers from the benchmark's
//! pool (`Pooled`), as in `engines/tcp/benches/smoltcp.rs`: an arriving
//! packet is made before counting and goes back to the pool in the call,
//! and a sent packet is taken from the pool in the call. Neither side has Ethernet or a route table beyond one on-link
//! prefix. The engine's memory is the caller's: its rows, its queue entries
//! and its port index are boxed slices made in setup, and its packets come
//! from the benchmark's pool (`Pooled`), so a warm row allocates nothing
//! (`Bench::steady_state` checks it).
//!
//! - `receive`: one IPv4 packet in, its data in the application's hands.
//!   The packet is made before counting, as IP would have it, in a buffer
//!   from the pool; the engine hands the application the part of it that
//!   is the data, in answer to the application's receive request
//!   (`ToUdp::Receive`), and builds the record as the answer is pulled.
//!   smoltcp copies the data into its socket ring and the application
//!   reads it there.
//! - `send`: the application's data out, one IPv4 packet on the wire. The
//!   application's data is in a buffer of its own, made before counting;
//!   the engine copies it into a packet from the pool, and the IP side
//!   writes its header and copies the datagram after it. smoltcp copies
//!   the data into its ring and then into the packet.
//!
//! The checks run outside timing: before timing, one call on each side is
//! compared with the RFC (the delivered data is the data sent; the packet
//! written parses, its UDP checksum verifies, and the UDP datagram is the
//! same octets on both sides, which RFC 768 fixes given the ports, data and
//! addresses). After timing, the last call's result is checked again.
//!
//! The instruction table after divan's is the number to compare.

use std::fmt;

use divan::Bencher;
use fictionet_bench_support::{Bench, Counter, Pooled};
use fictionet_codec::checksum::Internet;
use fictionet_codec::parse::{Bytewise, Span};
use fictionet_codec::{Emit, Fed};
use fictionet_core::endpoints::One;
use fictionet_core::pool::{Id, Packet, Packets};
use fictionet_core::{Down, Piece, SM, Source, Stream, Time, Up};
use fictionet_engine_udp::{
    Address, BindOutcome, BindRequest, Command, Config, Datagram, FromUdp, HostUp, Ip, IpRequest,
    IpUp, Received, SendOutcome, SendRequest, Udp, Upward,
};
use fictionet_interface_datagrams::{AddressFacts, LinkCast};
use fictionet_proto_ip::ip::{Ipv4, PutIpv4, ReadIpv4};
use fictionet_proto_udp::udp::Header;
use smoltcp::iface::{Config as InterfaceConfig, Interface, SocketHandle, SocketSet};
use smoltcp::phy::{ChecksumCapabilities, Device, DeviceCapabilities, Medium, RxToken, TxToken};
use smoltcp::socket::udp;
use smoltcp::time::Instant;
use smoltcp::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint, Ipv4Packet, UdpPacket};

const HERE: [u8; 4] = [10, 0, 0, 1];
const THERE: [u8; 4] = [10, 0, 0, 2];
const HERE_PORT: u16 = 4000;
const THERE_PORT: u16 = 5000;
const SIZES: [usize; 4] = [0, 64, 512, 1472];

fn main() {
    println!(
        "sizes: Datagram {} B, Held {} B, ReceivePort {} B, Address {} B, Pkt {} B, IcmpError::<Mem> {} B, HostUp {} B, Entry {} B, engine {} B; smoltcp socket {} B",
        size_of::<Datagram<Mem>>(),
        size_of::<fictionet_engine_udp::Held<Mem>>(),
        size_of::<fictionet_engine_udp::ReceivePort>(),
        size_of::<Address>(),
        size_of::<Pkt>(),
        size_of::<fictionet_engine_udp::IcmpError<Mem>>(),
        size_of::<HostUp<Mem>>(),
        size_of::<fictionet_engine_udp::Entry<Pkt>>(),
        size_of::<Engine>(),
        size_of::<udp::Socket<'static>>(),
    );
    fictionet_bench_support::main();
    parts();
}

#[derive(Clone, Copy)]
struct Size(usize);

impl fmt::Display for Size {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

/// Data whose every octet differs from its neighbour, so neither checksum
/// is trivially zero.
fn data(len: usize) -> Vec<u8> {
    (0..len)
        .map(|i| u8::try_from((i * 7 + 3) % 256).expect("below 256"))
        .collect()
}

const fn address(octets: [u8; 4]) -> Address {
    Address::V4(u32::from_be_bytes(octets))
}

/// The UDP checksum over the IPv4 pseudo-header (RFC 768).
fn udp_sum(source: [u8; 4], destination: [u8; 4], udp: &[u8]) -> u16 {
    let mut sum = Internet::new();
    sum.run(&source);
    sum.run(&destination);
    sum.run(&[0, 17]);
    sum.run(
        &u16::try_from(udp.len())
            .expect("a UDP length")
            .to_be_bytes(),
    );
    sum.run(udp);
    sum.value()
}

/// An IPv4 packet from `THERE` to `HERE` with this data, both checksums
/// right.
fn arriving(payload: &[u8]) -> Vec<u8> {
    let udp_len = 8 + payload.len();
    let mut packet = vec![0; 20 + udp_len];
    let ip = Ipv4 {
        traffic_class: 0,
        payload_length: u16::try_from(udp_len).expect("a UDP length"),
        identification: 1,
        dont_fragment: true,
        more_fragments: false,
        fragment_offset: 0,
        ttl: 64,
        protocol: 17,
        source: THERE,
        destination: HERE,
        options: Span { start: 0, end: 0 },
    };
    assert_eq!(
        PutIpv4::new(ip, &[]).unwrap().emit(&mut packet[..20]),
        (20, true)
    );
    let h = Header::new(
        THERE_PORT,
        HERE_PORT,
        u16::try_from(udp_len).expect("a UDP length"),
        0,
    );
    packet[20..28].copy_from_slice(&h.pz_write());
    packet[28..].copy_from_slice(payload);
    let field = match udp_sum(THERE, HERE, &packet[20..]) {
        0 => 0xffff,
        x => x,
    };
    packet[26..28].copy_from_slice(&field.to_be_bytes());
    packet
}

/// The IPv4 header of a packet, read and checked by the workspace codec.
fn read_ipv4(packet: &[u8]) -> Option<Ipv4> {
    let mut parser = ReadIpv4::new();
    parser.step(Time(0), &mut Piece::new(packet));
    match parser.next() {
        Some(Ok(Fed::Last(ip))) => Some(ip),
        _ => None,
    }
}

/// Checks a packet either side wrote against RFC 791 and RFC 768: it
/// parses, carries UDP from `HERE` to `THERE`, and its UDP checksum
/// verifies. Returns the UDP datagram.
fn check_sent(packet: &[u8], payload: &[u8]) -> Vec<u8> {
    let ip = read_ipv4(packet).expect("a valid IPv4 header");
    assert_eq!(ip.protocol, 17);
    assert_eq!((ip.source, ip.destination), (HERE, THERE));
    let udp = &packet[20..];
    assert_eq!(usize::from(ip.payload_length), udp.len());
    assert_eq!(udp_sum(HERE, THERE, udp), 0, "the UDP checksum verifies");
    assert_eq!(&udp[8..], payload);
    udp.to_vec()
}

struct Host;

impl Ip for Host {
    fn is_local(&self, a: &Address) -> bool {
        a.same(&address(HERE))
    }
    fn source(&self, _: &Address, _: u8) -> Option<Address> {
        Some(address(HERE))
    }
    fn max_sizes(&self, _: &Address, _: &Address, _: u8) -> (usize, usize) {
        (1480, 1480)
    }
    fn directed_broadcast(&self, _: &Address) -> bool {
        false
    }
}

/// A packet: a buffer from the benchmark's pool and the range of it the
/// packet shows. Dropping it gives the buffer back to the pool.
struct Pkt {
    /// None for a packet of no octets, which needs no buffer.
    buffer: Option<Pooled>,
    start: usize,
    end: usize,
}

impl Pkt {
    fn copy_of(octets: &[u8]) -> Self {
        Self {
            buffer: Some(Pooled::copy_of(octets)),
            start: 0,
            end: octets.len(),
        }
    }

    const fn empty() -> Self {
        Self {
            buffer: None,
            start: 0,
            end: 0,
        }
    }
}

impl AsRef<[u8]> for Pkt {
    fn as_ref(&self) -> &[u8] {
        match &self.buffer {
            Some(b) => &b.as_ref()[self.start..self.end],
            None => &[],
        }
    }
}

impl AsMut<[u8]> for Pkt {
    fn as_mut(&mut self) -> &mut [u8] {
        match &mut self.buffer {
            Some(b) => &mut b.as_mut()[self.start..self.end],
            None => &mut [],
        }
    }
}

impl Packet for Pkt {
    fn part(self, start: usize, end: usize) -> Option<Self> {
        if start > end || self.start + end > self.end {
            return None;
        }
        Some(Self {
            start: self.start + start,
            end: self.start + end,
            buffer: self.buffer,
        })
    }
}

/// For a profiler: with `UDP_BENCH_PROFILE` set to a number of calls, a
/// row makes that many calls and nothing else (no timing, no counting),
/// its inputs made in batches of 256 before each batch's calls; with
/// `UDP_BENCH_ROW` set too, only the row of that name (as in the
/// instruction table, "receive fictionet 1472") runs. Gives whether the
/// row is done.
fn profile<I, O>(row: &str, mut input: impl FnMut() -> I, mut call: impl FnMut(I) -> O) -> bool {
    let Ok(calls) = std::env::var("UDP_BENCH_PROFILE") else {
        return false;
    };
    if std::env::var("UDP_BENCH_ROW").is_ok_and(|only| only != row) {
        return true;
    }
    let calls: usize = calls.parse().expect("a number of calls");
    let mut left = calls;
    while left > 0 {
        let take = left.min(256);
        let batch: Vec<I> = (0..take).map(|_| input()).collect();
        for one in batch {
            std::hint::black_box(call(one));
        }
        left -= take;
    }
    true
}

/// Fills the benchmark pool's free list for `len`-octet buffers with as
/// many as a batch of inputs holds at once, so dropping them in the
/// counted calls never grows it.
fn warm(len: usize) {
    let held: Vec<Pkt> = (0..512).map(|_| Pkt::copy_of(&vec![0; len])).collect();
    drop(held);
}

/// The benchmark's packet pool, as the engine sees it.
struct Pool;

impl Packets for Pool {
    type Packet = Pkt;
    fn take(&mut self, len: usize) -> Option<Pkt> {
        Some(Pkt {
            buffer: Some(Pooled::take(len)),
            start: 0,
            end: len,
        })
    }
}

/// One receive port, as smoltcp has one socket, and room for 192 queued
/// datagrams; at most 1500 octets of unread datagrams, as smoltcp's ring.
type Mem = fictionet_heap::udp::Heap<Host, (), Pkt, Pool>;
type Engine = Udp<Mem>;

/// The engine, with its one receive port bound, and that port's handle.
fn ours() -> (Engine, Id) {
    let config = Config {
        receive_buffer: 1500,
        report_capacity: 4,
        ephemeral_low: 49152,
        ephemeral_high: 65535,
        report_unreachable: true,
        require_checksum: false,
    };
    let memory = Mem::pools(
        fictionet_heap::udp::Sizes {
            rows: 1,
            entries: 192,
            reports: 4,
            sends: 4,
            buckets: 1,
        },
        Pool,
    );
    let mut udp: Engine =
        Udp::new(config, Host, memory, &mut Stream::new([3; 32])).expect("valid settings");
    let mut bind = One(Some(Down(Command::<Mem>::Bind(BindRequest {
        address: None,
        port: HERE_PORT,
        remote: None,
    }))));
    assert!(SM::<Down<Command<Mem>>>::step(&mut udp, Time(0), &mut bind).is_some());
    let Some(Up(FromUdp::Bound {
        outcome: BindOutcome::Bound(_),
        handle: Some(port),
    })) = Source::<Up<HostUp<Mem>>>::next(&mut udp)
    else {
        panic!("bound");
    };
    (udp, port)
}

/// The record IP passes up for an IPv4 packet in `packet`: its header read
/// by the workspace codec, the UDP datagram the part after it.
fn passed_up(packet: Pkt) -> Datagram<Mem> {
    let ip = read_ipv4(packet.as_ref()).expect("a valid IPv4 header");
    assert_eq!(ip.protocol, 17);
    let destination = address(ip.destination);
    let end = 20 + usize::from(ip.payload_length);
    Received {
        datagram: fictionet_interface_datagrams::Datagram {
            source: address(ip.source),
            destination,
            specific_destination: Some(destination),
            bytes: packet.part(20, end).expect("the datagram is in the packet"),
            options: Pkt::empty(),
            tos: ip.traffic_class,
            reply_allowed: true,
            directed_broadcast: false,
        },
        facts: AddressFacts {
            interface_addresses: (),
            link: LinkCast::Unicast,
            source_directed_broadcast: false,
            from_outside: true,
            source_anycast: false,
        },
    }
}

/// The application's receive request on `port`, and its answer.
#[inline]
fn ours_recv(udp: &mut Engine, port: Id) -> Option<Up<HostUp<Mem>>> {
    let mut one = One(Some(Down(Command::<Mem>::Receive(port))));
    SM::<Down<Command<Mem>>>::step(udp, Time(0), &mut one);
    Source::<Up<HostUp<Mem>>>::next(udp)
}

/// One packet up through IPv4 and the engine to the application's receive
/// request on `port`. Gives the data's length and first octet, which depend
/// on the work.
#[inline(never)]
fn ours_receive(udp: &mut Engine, port: Id, packet: Pkt) -> (usize, u8) {
    let d = passed_up(packet);
    let mut one = One(Some(Up(IpUp::<Mem>::Upward(Upward::Transport {
        protocol: 17,
        d,
    }))));
    SM::<Up<IpUp<Mem>>>::step(udp, Time(0), &mut one);
    // The datagram is built as the answer is pulled; its data is the
    // packet's own octets.
    let Some(Up(HostUp::<Mem>::Received {
        held: Some(held), ..
    })) = ours_recv(udp, port)
    else {
        panic!("delivered");
    };
    let data = held.datagram.data.as_ref();
    (data.len(), data.first().copied().unwrap_or(0))
}

/// The application's data down through the engine and IPv4 into `out`.
/// Gives the packet's length.
#[inline(never)]
fn ours_send(udp: &mut Engine, data: Pkt, out: &mut [u8]) -> usize {
    let s = SendRequest::<Mem> {
        src_port: HERE_PORT,
        source: None,
        destination: address(THERE),
        dst_port: THERE_PORT,
        data,
        options: Pkt::empty(),
        ttl: Some(64),
        tos: None,
        checksum_off: false,
    };
    let mut one = One(Some(Down(Command::<Mem>::Send(s))));
    SM::<Down<Command<Mem>>>::step(udp, Time(0), &mut one);
    let Some(Up(FromUdp::Sent(SendOutcome::Sent { .. }))) = Source::<Up<HostUp<Mem>>>::next(udp)
    else {
        panic!("sent");
    };
    let Some(Down(IpRequest::<Mem>::Send(o))) = Source::<Down<IpRequest<Mem>>>::next(udp) else {
        panic!("a SEND for IP");
    };
    let datagram = o.payload.as_ref();
    let udp_len = datagram.len();
    let Address::V4(from) = o.source else {
        panic!("IPv4");
    };
    let Address::V4(to) = o.destination else {
        panic!("IPv4");
    };
    let ip = Ipv4 {
        traffic_class: o.tos,
        payload_length: u16::try_from(udp_len).expect("a UDP length"),
        identification: 0,
        dont_fragment: true,
        more_fragments: false,
        fragment_offset: 0,
        ttl: o.hop_limit.unwrap_or(64),
        protocol: 17,
        source: from.to_be_bytes(),
        destination: to.to_be_bytes(),
        options: Span { start: 0, end: 0 },
    };
    let (_, done) = PutIpv4::new(ip, &[]).unwrap().emit(&mut out[..20]);
    assert!(done);
    out[20..20 + udp_len].copy_from_slice(datagram);
    // IP's result of the SEND comes back up, as the interface has it.
    let mut result = One(Some(Up(IpUp::<Mem>::Done {
        protocol: 17,
        result: fictionet_engine_udp::SendResult::Sent,
    })));
    SM::<Up<IpUp<Mem>>>::step(udp, Time(0), &mut result);
    let Some(Up(HostUp::<Mem>::IpResult { .. })) = Source::<Up<HostUp<Mem>>>::next(udp) else {
        panic!("the result goes up");
    };
    20 + udp_len
}

/// A device that holds at most one arriving packet and the last packet
/// sent, both buffers from the benchmark's pool, as the engine's packets
/// are: an arriving packet goes back to the pool when smoltcp is done with
/// it, and a sent one when the next is sent.
struct Wire {
    arriving: Option<Pooled>,
    sent: Option<Pooled>,
}

impl Wire {
    fn sent(&self) -> &[u8] {
        match &self.sent {
            Some(p) => p.as_ref(),
            None => &[],
        }
    }
}

struct Rx(Pooled);

impl RxToken for Rx {
    fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
        f(self.0.as_ref())
    }
}

struct Tx<'a>(&'a mut Option<Pooled>);

impl TxToken for Tx<'_> {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
        let mut packet = Pooled::take(len);
        let out = f(packet.as_mut());
        *self.0 = Some(packet);
        out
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
    iface: Interface,
    sockets: SocketSet<'static>,
    socket: SocketHandle,
    wire: Wire,
}

fn smol() -> Smol {
    let mut wire = Wire {
        arriving: None,
        sent: None,
    };
    let mut config = InterfaceConfig::new(HardwareAddress::Ip);
    config.random_seed = 1;
    let mut iface = Interface::new(config, &mut wire, Instant::from_millis(0));
    iface.update_ip_addrs(|addresses| {
        addresses
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24))
            .unwrap();
    });
    let buffer = || udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 8], vec![0; 1500]);
    let mut socket = udp::Socket::new(buffer(), buffer());
    socket.bind(HERE_PORT).expect("a free port");
    let mut sockets = SocketSet::new(Vec::new());
    let socket = sockets.add(socket);
    Smol {
        iface,
        sockets,
        socket,
        wire,
    }
}

#[inline(never)]
fn smol_receive(s: &mut Smol, packet: Pooled) -> (usize, u8) {
    s.wire.arriving = Some(packet);
    s.iface
        .poll(Instant::from_millis(0), &mut s.wire, &mut s.sockets);
    let socket = s.sockets.get_mut::<udp::Socket<'_>>(s.socket);
    let (data, _) = socket.recv().expect("delivered");
    (data.len(), data.first().copied().unwrap_or(0))
}

#[inline(never)]
fn smol_send(s: &mut Smol, payload: &'static [u8]) -> usize {
    let to = IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), THERE_PORT);
    let socket = s.sockets.get_mut::<udp::Socket<'_>>(s.socket);
    socket.send_slice(payload, to).expect("room to send");
    s.iface
        .poll(Instant::from_millis(0), &mut s.wire, &mut s.sockets);
    s.wire.sent().len()
}

fn leak(bytes: Vec<u8>) -> &'static [u8] {
    Box::leak(bytes.into_boxed_slice())
}

#[divan::bench(args = SIZES)]
fn receive_fictionet(bencher: Bencher<'_, '_>, size: usize) {
    let payload = data(size);
    let packet = arriving(&payload);
    warm(packet.len());
    warm(0);
    let (mut udp, port) = ours();
    assert_eq!(
        ours_receive(&mut udp, port, Pkt::copy_of(&packet)),
        (size, payload.first().copied().unwrap_or(0))
    );
    let row = format!("receive fictionet {}", Size(size));
    if profile(
        &row,
        || Pkt::copy_of(&packet),
        |p| ours_receive(&mut udp, port, p),
    ) {
        return;
    }
    let calls = Bench::new(bencher)
        .case(&row)
        .bytes(size)
        .steady_state()
        .run_with(
            || Pkt::copy_of(&packet),
            |p| ours_receive(&mut udp, port, p),
        );
    assert!(calls > 0);
    assert!(
        matches!(
            ours_recv(&mut udp, port),
            Some(Up(HostUp::<Mem>::Received { held: None, .. }))
        ),
        "every datagram was read"
    );
}

#[divan::bench(args = SIZES)]
fn receive_smoltcp(bencher: Bencher<'_, '_>, size: usize) {
    let payload = data(size);
    let packet = arriving(&payload);
    warm(packet.len());
    // smoltcp's own parser takes the packet as well.
    let ip = Ipv4Packet::new_checked(&packet[..]).expect("smoltcp parses it");
    assert!(ip.verify_checksum());
    assert!(UdpPacket::new_checked(ip.payload()).is_ok());
    let mut s = smol();
    assert_eq!(
        smol_receive(&mut s, Pooled::copy_of(&packet)),
        (size, payload.first().copied().unwrap_or(0))
    );
    let calls = Bench::new(bencher)
        .case(format!("receive smoltcp {}", Size(size)))
        .bytes(size)
        .steady_state()
        .run_with(|| Pooled::copy_of(&packet), |p| smol_receive(&mut s, p));
    assert!(calls > 0);
    let socket = s.sockets.get_mut::<udp::Socket<'_>>(s.socket);
    assert!(socket.recv().is_err(), "every datagram was read");
    assert!(s.wire.sent().is_empty(), "nothing was sent in reply");
}

#[divan::bench(args = SIZES)]
fn send_fictionet(bencher: Bencher<'_, '_>, size: usize) {
    let payload = leak(data(size));
    warm(size);
    warm(size + 8);
    warm(0);
    let (mut udp, _) = ours();
    let mut out = vec![0u8; 2048];
    let len = ours_send(&mut udp, Pkt::copy_of(payload), &mut out);
    let first = check_sent(&out[..len], payload);
    // The same datagram as smoltcp's for the same ports, data and
    // addresses.
    let mut s = smol();
    let theirs = smol_send(&mut s, payload);
    assert_eq!(first, check_sent(&s.wire.sent()[..theirs], payload));
    let row = format!("send fictionet {}", Size(size));
    if profile(
        &row,
        || Pkt::copy_of(payload),
        |d| ours_send(&mut udp, d, &mut out),
    ) {
        return;
    }
    let calls = Bench::new(bencher)
        .case(&row)
        .bytes(size)
        .steady_state()
        .run_with(
            || Pkt::copy_of(payload),
            |d| ours_send(&mut udp, d, &mut out),
        );
    assert!(calls > 0);
    assert_eq!(check_sent(&out[..len], payload), first);
}

#[divan::bench(args = SIZES)]
fn send_smoltcp(bencher: Bencher<'_, '_>, size: usize) {
    let payload = leak(data(size));
    warm(size + 28);
    let mut s = smol();
    let len = smol_send(&mut s, payload);
    let first = check_sent(&s.wire.sent()[..len], payload);
    let calls = Bench::new(bencher)
        .case(format!("send smoltcp {}", Size(size)))
        .bytes(size)
        .steady_state()
        .run(|| smol_send(&mut s, payload));
    assert!(calls > 0);
    assert_eq!(check_sent(&s.wire.sent()[..len], payload), first);
}

/// Where the engine's receive time goes: instructions per call of the
/// IPv4 parse the harness does for it, of the engine's step on one
/// datagram, and of the receive request and the pull of its answer that
/// hand it out, each counted apart over
/// the same packets as `receive_fictionet`, the cost of starting and
/// stopping the counter taken off. Printed for the board, not timed.
fn parts() {
    const CALLS: u64 = 10_000;
    let Some(counter) = Counter::open() else {
        return;
    };
    if std::env::args().any(|a| a == "--test") {
        return;
    }
    let empty = {
        counter.reset();
        for _ in 0..CALLS {
            counter.enable();
            counter.disable();
        }
        counter.read().instructions
    };
    println!(
        "receive parts, instructions per call (ipv4 parse and record, engine step, receive request and its answer):"
    );
    for size in SIZES {
        let payload = data(size);
        let packet = arriving(&payload);
        let (mut udp, port) = ours();
        let mut counts = [0u64; 3];
        for _ in 0..CALLS {
            let p = Pkt::copy_of(&packet);
            counter.reset();
            counter.enable();
            let d = std::hint::black_box(passed_up(std::hint::black_box(p)));
            counter.disable();
            counts[0] += counter.read().instructions;
            let mut one = One(Some(Up(IpUp::<Mem>::Upward(Upward::Transport {
                protocol: 17,
                d,
            }))));
            counter.reset();
            counter.enable();
            SM::<Up<IpUp<Mem>>>::step(&mut udp, Time(0), &mut one);
            counter.disable();
            counts[1] += counter.read().instructions;
            counter.reset();
            counter.enable();
            let got = match ours_recv(&mut udp, port) {
                Some(Up(HostUp::<Mem>::Received { held: Some(h), .. })) => {
                    Some(std::hint::black_box(h.datagram.data.as_ref().len()))
                }
                _ => None,
            };
            counter.disable();
            counts[2] += counter.read().instructions;
            assert_eq!(got, Some(size));
        }
        let per = |c: u64| (c.saturating_sub(empty)) / CALLS;
        println!(
            "  {size:>5}: {} {} {}",
            per(counts[0]),
            per(counts[1]),
            per(counts[2])
        );
    }
}
