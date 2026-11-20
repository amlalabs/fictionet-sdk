//! The UDP engine against smoltcp 0.14's UDP socket, on the same useful
//! work: an IPv4 packet in, its data in the application's hands; and the
//! application's data out, an IPv4 packet on the wire.
//!
//! Both sides parse and check the IPv4 header and the UDP checksum on the
//! way in and write both on the way out. smoltcp runs its whole interface
//! (`Interface::poll` over a device that holds one packet, `Medium::Ip`,
//! checksums on); the engine runs behind the workspace's IPv4 codec, which
//! is what an IP layer does for it. Neither side has Ethernet or a route
//! table beyond one on-link prefix. smoltcp copies received data into its
//! socket ring and the application reads it there; the engine hands the
//! application a span of the packet. smoltcp copies sent data into its
//! ring and then into the packet; the engine copies it once, into the
//! packet. Each is its own design, timed as built.
//!
//! The checks run outside timing: before timing, one call on each side is
//! compared with the RFC (the delivered data is the data sent; the packet
//! written parses, its UDP checksum verifies, and the UDP datagram is the
//! same octets on both sides, which RFC 768 fixes given the ports, data
//! and addresses). After timing, the last call's result is checked again.

use std::fmt;

use divan::Bencher;
use fictionet_bench_support::{Bench, Counter};
use fictionet_codec::checksum::Internet;
use fictionet_codec::parse::{Bytewise, Span};
use fictionet_codec::{Emit, Fed, Layout};
use fictionet_core::endpoints::One;
use fictionet_core::{Down, Piece, SM, Source, Stream, Time, Up};
use fictionet_engine_udp::{
    Address, Answer, Binding, Command, Config, Datagram, Delivery, Ip, IpInput, IpOutput, Send, Udp,
};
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
    // What one arrival moves: the engine copies these through its queue.
    println!(
        "sizes: Datagram {} B, Delivery {} B, Received {} B, IcmpReport {} B, engine {} B; smoltcp socket {} B",
        size_of::<Datagram<&[u8]>>(),
        size_of::<Delivery<&[u8]>>(),
        size_of::<fictionet_engine_udp::Received<&[u8]>>(),
        size_of::<fictionet_engine_udp::IcmpReport<&[u8]>>(),
        size_of::<Engine<'static>>(),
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
    let h = Header {
        source: THERE_PORT,
        destination: HERE_PORT,
        length: u16::try_from(udp_len).expect("a UDP length"),
        checksum: 0,
    };
    assert_eq!(
        Header::emitter(&h, &[]).unwrap().emit(&mut packet[20..28]),
        (8, true)
    );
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

/// Room for one full-size datagram on each side: 1500 octets of buffer (the
/// engine needs 188 rows for that, every datagram taking at least 8), and
/// one endpoint, as smoltcp has one socket.
type Engine<'a> = Udp<Host, &'a [u8], 1, 192>;

fn ours() -> (Engine<'static>, Binding) {
    let config = Config {
        receive_buffer: 1500,
        report_capacity: 4,
        ephemeral_low: 49152,
        ephemeral_high: 65535,
        report_unreachable: true,
        require_checksum: false,
    };
    let mut udp: Engine<'static> =
        Udp::new(config, Host, &mut Stream::new([3; 32])).expect("valid settings");
    let mut bind = One(Some(Down(Command::Bind {
        address: None,
        port: HERE_PORT,
    })));
    assert!(SM::<Down<Command<&[u8]>>>::step(&mut udp, Time(0), &mut bind).is_some());
    let Some(Answer::Bound { result: Ok(b), .. }) = udp.answer() else {
        panic!("bound");
    };
    (udp, b)
}

/// One packet up through IPv4 and the engine to the application. Gives the
/// data's length and first octet, which depend on the work.
#[inline(never)]
fn ours_receive(udp: &mut Engine<'static>, b: &Binding, packet: &'static [u8]) -> (usize, u8) {
    let ip = read_ipv4(packet).expect("a valid IPv4 header");
    assert_eq!(ip.protocol, 17);
    let destination = address(ip.destination);
    let d = Datagram {
        source: address(ip.source),
        destination,
        specific_destination: destination,
        bytes: &packet[20..20 + usize::from(ip.payload_length)],
        options: &[],
        tos: ip.traffic_class,
        reply_allowed: true,
        directed_broadcast: false,
    };
    let mut one = One(Some(Up(IpInput::Datagram(d))));
    SM::<Up<IpInput<&[u8]>>>::step(udp, Time(0), &mut one);
    // IP takes the verdict, a release, before it gives the next datagram.
    let verdict = Source::<Down<IpOutput<&[u8]>>>::next(udp);
    assert!(matches!(verdict, Some(Down(IpOutput::Release))));
    // The application reads the datagram where the engine keeps it.
    let seen = udp.read_with(b, |d| match d {
        Delivery::Datagram(r) => {
            let data = &r.bytes[r.data.start..r.data.end];
            Some((data.len(), data.first().copied().unwrap_or(0)))
        }
        Delivery::IcmpError(_) => None,
    });
    seen.flatten().expect("delivered")
}

/// The application's data down through the engine and IPv4 into `out`.
/// Gives the packet's length.
#[inline(never)]
fn ours_send(
    udp: &mut Engine<'static>,
    b: Binding,
    payload: &'static [u8],
    out: &mut [u8],
) -> usize {
    let s = Send {
        binding: b,
        source: None,
        destination: address(THERE),
        destination_port: THERE_PORT,
        payload,
        options: &[],
        ttl: Some(64),
        tos: None,
        dont_fragment: true,
        checksum: true,
    };
    let mut one = One(Some(Down(Command::Send(s))));
    SM::<Down<Command<&[u8]>>>::step(udp, Time(0), &mut one);
    let Some(Answer::Sent(Ok(source))) = udp.answer() else {
        panic!("sent");
    };
    let Some(Down(IpOutput::Send(o))) = Source::<Down<IpOutput<&[u8]>>>::next(udp) else {
        panic!("a datagram for IP");
    };
    let udp_len = 8 + o.payload.len();
    let Address::V4(from) = source else {
        panic!("IPv4");
    };
    let Address::V4(to) = o.destination else {
        panic!("IPv4");
    };
    let ip = Ipv4 {
        traffic_class: o.tos.unwrap_or(0),
        payload_length: u16::try_from(udp_len).expect("a UDP length"),
        identification: 0,
        dont_fragment: o.dont_fragment,
        more_fragments: false,
        fragment_offset: 0,
        ttl: o.ttl.unwrap_or(64),
        protocol: 17,
        source: from.to_be_bytes(),
        destination: to.to_be_bytes(),
        options: Span { start: 0, end: 0 },
    };
    let (_, done) = PutIpv4::new(ip, &[]).unwrap().emit(&mut out[..20]);
    assert!(done);
    out[20..28].copy_from_slice(&o.header);
    out[28..28 + o.payload.len()].copy_from_slice(o.payload);
    20 + udp_len
}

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
    iface: Interface,
    sockets: SocketSet<'static>,
    socket: SocketHandle,
    wire: Wire,
}

fn smol() -> Smol {
    let mut wire = Wire {
        arriving: None,
        sent: Vec::with_capacity(2048),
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
fn smol_receive(s: &mut Smol, packet: &'static [u8]) -> (usize, u8) {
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
    s.wire.sent.len()
}

fn leak(bytes: Vec<u8>) -> &'static [u8] {
    Box::leak(bytes.into_boxed_slice())
}

#[divan::bench(args = SIZES)]
fn receive_fictionet(bencher: Bencher<'_, '_>, size: usize) {
    let payload = data(size);
    let packet = leak(arriving(&payload));
    let (mut udp, b) = ours();
    assert_eq!(
        ours_receive(&mut udp, &b, packet),
        (size, payload.first().copied().unwrap_or(0))
    );
    let calls = Bench::new(bencher)
        .case(format!("receive fictionet {}", Size(size)))
        .bytes(size)
        .steady_state()
        .run(|| ours_receive(&mut udp, &b, packet));
    assert!(calls > 0);
    assert!(udp.read(&b).is_none(), "every datagram was read");
}

#[divan::bench(args = SIZES)]
fn receive_smoltcp(bencher: Bencher<'_, '_>, size: usize) {
    let payload = data(size);
    let packet = leak(arriving(&payload));
    // smoltcp's own parser takes the packet as well.
    let ip = Ipv4Packet::new_checked(packet).expect("smoltcp parses it");
    assert!(ip.verify_checksum());
    assert!(UdpPacket::new_checked(ip.payload()).is_ok());
    let mut s = smol();
    assert_eq!(
        smol_receive(&mut s, packet),
        (size, payload.first().copied().unwrap_or(0))
    );
    let calls = Bench::new(bencher)
        .case(format!("receive smoltcp {}", Size(size)))
        .bytes(size)
        .steady_state()
        .run(|| smol_receive(&mut s, packet));
    assert!(calls > 0);
    let socket = s.sockets.get_mut::<udp::Socket<'_>>(s.socket);
    assert!(socket.recv().is_err(), "every datagram was read");
    assert!(s.wire.sent.is_empty(), "nothing was sent in reply");
}

#[divan::bench(args = SIZES)]
fn send_fictionet(bencher: Bencher<'_, '_>, size: usize) {
    let payload = leak(data(size));
    let (mut udp, b) = ours();
    let mut out = vec![0u8; 2048];
    let len = ours_send(&mut udp, b, payload, &mut out);
    let first = check_sent(&out[..len], payload);
    // The same datagram as smoltcp's for the same ports, data and
    // addresses.
    let mut s = smol();
    let theirs = smol_send(&mut s, payload);
    assert_eq!(first, check_sent(&s.wire.sent[..theirs], payload));
    let calls = Bench::new(bencher)
        .case(format!("send fictionet {}", Size(size)))
        .bytes(size)
        .steady_state()
        .run(|| ours_send(&mut udp, b, payload, &mut out));
    assert!(calls > 0);
    assert_eq!(check_sent(&out[..len], payload), first);
}

#[divan::bench(args = SIZES)]
fn send_smoltcp(bencher: Bencher<'_, '_>, size: usize) {
    let payload = leak(data(size));
    let mut s = smol();
    let len = smol_send(&mut s, payload);
    let first = check_sent(&s.wire.sent[..len], payload);
    let calls = Bench::new(bencher)
        .case(format!("send smoltcp {}", Size(size)))
        .bytes(size)
        .steady_state()
        .run(|| smol_send(&mut s, payload));
    assert!(calls > 0);
    assert_eq!(check_sent(&s.wire.sent[..len], payload), first);
}

/// Where the engine's receive time goes: instructions per call of the
/// IPv4 parse the harness does for it, of the engine's step on one
/// datagram, and of the read that hands it out, each counted apart over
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
    println!("receive parts, instructions per call (ipv4 parse, engine step, engine read):");
    for size in SIZES {
        let payload = data(size);
        let packet = leak(arriving(&payload));
        let (mut udp, b) = ours();
        let mut counts = [0u64; 3];
        for _ in 0..CALLS {
            counter.reset();
            counter.enable();
            let ip = std::hint::black_box(read_ipv4(std::hint::black_box(packet))).expect("valid");
            counter.disable();
            counts[0] += counter.read().instructions;
            let destination = address(ip.destination);
            let d = Datagram {
                source: address(ip.source),
                destination,
                specific_destination: destination,
                bytes: &packet[20..20 + usize::from(ip.payload_length)],
                options: &[],
                tos: ip.traffic_class,
                reply_allowed: true,
                directed_broadcast: false,
            };
            let mut one = One(Some(Up(IpInput::Datagram(d))));
            counter.reset();
            counter.enable();
            SM::<Up<IpInput<&[u8]>>>::step(&mut udp, Time(0), &mut one);
            let verdict = Source::<Down<IpOutput<&[u8]>>>::next(&mut udp);
            counter.disable();
            counts[1] += counter.read().instructions;
            assert!(matches!(verdict, Some(Down(IpOutput::Release))));
            counter.reset();
            counter.enable();
            let got = std::hint::black_box(udp.read_with(&b, |d| match d {
                Delivery::Datagram(r) => Some(r.data.end - r.data.start),
                Delivery::IcmpError(_) => None,
            }));
            counter.disable();
            counts[2] += counter.read().instructions;
            assert_eq!(got, Some(Some(size)));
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
