//! What the differential tests share: a host with a list of addresses and
//! path sizes, an engine built over it, and the calls that drive the
//! engine through its public interface the way a host does.

#![allow(dead_code)]

use fictionet_codec::checksum::Internet;
use fictionet_codec::parse::Bytewise;
use fictionet_core::pool::{FreeList, Id, Packet, Packets, Slot};
use fictionet_core::{Down, FromIter, SM, Source, Stream, Time, Up};
use fictionet_engine_udp::{
    Address, BindOutcome, BindRefusal, BindRequest, Command, Config, Fixed, FromUdp, HostUp,
    IcmpError, Ip, IpRequest, IpSend, IpUp, Pools, Received, SendOutcome, SendRefusal, SendRequest,
    Udp, Upward, Waiting,
};
use fictionet_interface_datagrams::{AddressFacts, LinkCast};

/// A host: its unicast addresses, and the `MMS_R` and `MMS_S` IP reports for
/// every path (RFC 1122 3.3.3: transport-layer message sizes, the UDP
/// header included).
#[derive(Clone)]
pub struct Host {
    pub addresses: Vec<Address>,
    pub mms_r: usize,
    pub mms_s: usize,
    /// Addresses IP knows as directed broadcasts (RFC 1122 3.2.1.3).
    pub broadcasts: Vec<Address>,
}

impl Host {
    pub fn new(addresses: &[Address]) -> Self {
        Self {
            addresses: addresses.to_vec(),
            mms_r: 65535,
            mms_s: 65535,
            broadcasts: Vec::new(),
        }
    }
}

impl Ip for Host {
    fn is_local(&self, address: &Address) -> bool {
        self.addresses.iter().any(|a| a.same(address))
    }
    fn source(&self, remote: &Address, _: u8) -> Option<Address> {
        self.addresses
            .iter()
            .copied()
            .find(|a| a.is_v4() == remote.is_v4())
    }
    fn max_sizes(&self, _: &Address, _: &Address, _: u8) -> (usize, usize) {
        (self.mms_r, self.mms_s)
    }
    fn directed_broadcast(&self, address: &Address) -> bool {
        self.broadcasts.iter().any(|a| a.same(address))
    }
}

pub const fn v4(a: u8, b: u8, c: u8, d: u8) -> Address {
    Address::V4(u32::from_be_bytes([a, b, c, d]))
}

pub const fn v6(words: [u16; 8]) -> Address {
    let mut value = 0u128;
    let mut i = 0;
    while i < 8 {
        value = (value << 16) | words[i] as u128;
        i += 1;
    }
    Address::V6(value)
}

pub fn octets(a: &Address) -> Vec<u8> {
    match a {
        Address::V4(x) => x.to_be_bytes().to_vec(),
        Address::V6(x) => x.to_be_bytes().to_vec(),
    }
}

/// A packet: octets and the range of them it shows.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Buf {
    bytes: Vec<u8>,
    start: usize,
    end: usize,
}

impl Buf {
    pub fn of(bytes: &[u8]) -> Self {
        Self {
            bytes: bytes.to_vec(),
            start: 0,
            end: bytes.len(),
        }
    }
}

impl AsRef<[u8]> for Buf {
    fn as_ref(&self) -> &[u8] {
        &self.bytes[self.start..self.end]
    }
}

impl AsMut<[u8]> for Buf {
    fn as_mut(&mut self) -> &mut [u8] {
        &mut self.bytes[self.start..self.end]
    }
}

impl Packet for Buf {
    fn part(self, start: usize, end: usize) -> Option<Self> {
        if start > end || self.start + end > self.end {
            return None;
        }
        Some(Self {
            start: self.start + start,
            end: self.start + end,
            bytes: self.bytes,
        })
    }
}

/// A packet pool that always has a packet.
pub struct Pkts;

impl Packets for Pkts {
    type Packet = Buf;
    fn take(&mut self, len: usize) -> Option<Buf> {
        Some(Buf::of(&vec![0; len]))
    }
}

/// Sixteen receive ports, sixty-four queue entries, eight ICMP errors,
/// sixty-four SEND places and thirteen buckets, held inline.
/// The memory the tests build the engine on.
pub type Mem = Fixed<Host, (), Buf, Pkts, 16, 64, 8, 64, 13>;
pub type Engine = Udp<Mem>;

pub const fn config() -> Config {
    Config {
        receive_buffer: 256,
        report_capacity: 4,
        ephemeral_low: 49152,
        ephemeral_high: 65535,
        report_unreachable: true,
        require_checksum: false,
    }
}

pub fn engine(host: Host) -> Engine {
    engine_with(host, config())
}

pub fn try_engine(host: Host, config: Config) -> Option<Engine> {
    let memory = Pools {
        rows: FreeList::new([const { Slot::empty() }; 16]),
        entries: FreeList::new([const { Slot::empty() }; 64]),
        reports: FreeList::new([const { Slot::empty() }; 8]),
        sends: [Waiting::EMPTY; 64],
        index: [None; 13],
        packets: Pkts,
    };
    Udp::new(config, host, memory, &mut Stream::new([7; 32]))
}

pub fn engine_with(host: Host, config: Config) -> Engine {
    try_engine(host, config).expect("valid settings")
}

/// A receive port as the tests name it: its record's fields and the handle
/// the engine gave it.
#[derive(Clone, Copy, Debug)]
pub struct Binding {
    pub address: Option<Address>,
    pub port: u16,
    pub handle: Id,
}

/// Gives one request and takes its answer.
pub fn command(udp: &mut Engine, c: Command<Mem>) -> HostUp<Mem> {
    let mut one = FromIter(std::iter::once(Down(c)));
    let took = SM::<Down<Command<Mem>>>::step(udp, Time(0), &mut one);
    assert!(took.is_some(), "the engine takes a request when none waits");
    match Source::<Up<HostUp<Mem>>>::next(udp) {
        Some(Up(a)) => a,
        None => panic!("the answer goes up first"),
    }
}

/// Whether two receive ports on one port overlap.
pub const fn overlap(a: &Binding, b: &Binding) -> bool {
    if a.port != b.port {
        return false;
    }
    match (&a.address, &b.address) {
        (Some(x), Some(y)) => x.same(y),
        _ => true,
    }
}

pub fn bind(udp: &mut Engine, address: Option<Address>, port: u16) -> Result<Binding, BindRefusal> {
    match command(
        udp,
        Command::<Mem>::Bind(BindRequest {
            address,
            port,
            remote: None,
        }),
    ) {
        FromUdp::Bound {
            outcome: BindOutcome::Bound(b),
            handle: Some(handle),
        } => {
            assert_eq!(
                b.address.is_some(),
                address.is_some(),
                "the port has the address asked for"
            );
            if port != 0 {
                assert_eq!(b.port, port);
            }
            Ok(Binding {
                address: b.address,
                port: b.port,
                handle,
            })
        }
        FromUdp::Bound {
            outcome: BindOutcome::Refused(e),
            handle: None,
        } => Err(e),
        _ => panic!("a bind is answered"),
    }
}

/// Closes a receive port.
pub fn unbind(udp: &mut Engine, b: Binding) {
    assert!(
        matches!(command(udp, Command::<Mem>::Close(b.handle)), FromUdp::Closed(h) if h == b.handle)
    );
}

pub fn request(from: Binding, to: Address, port: u16, data: &[u8]) -> SendRequest<Mem> {
    SendRequest::<Mem> {
        src_port: from.port,
        source: from.address,
        destination: to,
        dst_port: port,
        data: Buf::of(data),
        options: Buf::of(&[]),
        ttl: None,
        tos: None,
        checksum_off: false,
    }
}

/// Gives a send and takes its answer: the source of the SEND that went
/// to IP, or why it was refused.
pub fn send(udp: &mut Engine, s: SendRequest<Mem>) -> Result<Address, SendRefusal> {
    match command(udp, Command::<Mem>::Send(s)) {
        FromUdp::Sent(SendOutcome::Sent { o, .. }) => Ok(o.source),
        FromUdp::Sent(SendOutcome::Refused(e)) => Err(e),
        _ => panic!("a send is answered"),
    }
}

/// The next thing the engine gives IP, if any.
pub fn next_out(udp: &mut Engine) -> Option<IpRequest<Mem>> {
    Source::<Down<IpRequest<Mem>>>::next(udp).map(|Down(o)| o)
}

/// The next request for IP, which must be a SEND.
pub fn outgoing(udp: &mut Engine) -> IpSend<Mem> {
    match next_out(udp) {
        Some(IpRequest::<Mem>::Send(o)) => o,
        Some(IpRequest::<Mem>::PortUnreachable(_)) => panic!("expected a send, got a report"),
        Some(IpRequest::<Mem>::Query(_)) => panic!("expected a send, got advice"),
        Some(_) => panic!("expected a send, got a request UDP never makes"),
        None => panic!("expected a send, got nothing"),
    }
}

/// The UDP datagram a SEND puts on the wire: header and data.
pub fn wire(o: &IpSend<Mem>) -> Vec<u8> {
    o.payload.as_ref().to_vec()
}

/// What IP passes up with a datagram, as the test builds it; `arrive`
/// makes the shared record of it.
#[derive(Clone)]
pub struct Datagram {
    pub source: Address,
    pub destination: Address,
    pub specific_destination: Address,
    pub bytes: Vec<u8>,
    pub options: Vec<u8>,
    pub tos: u8,
    pub reply_allowed: bool,
    pub directed_broadcast: bool,
}

pub const fn datagram(source: Address, destination: Address, bytes: Vec<u8>) -> Datagram {
    Datagram {
        source,
        destination,
        specific_destination: destination,
        bytes,
        options: Vec::new(),
        tos: 0,
        reply_allowed: true,
        directed_broadcast: false,
    }
}

/// The shared record IP passes up for `d`.
pub fn record(d: &Datagram) -> fictionet_engine_udp::Datagram<Mem> {
    Received {
        datagram: fictionet_interface_datagrams::Datagram {
            source: d.source,
            destination: d.destination,
            specific_destination: Some(d.specific_destination),
            bytes: Buf::of(&d.bytes),
            options: Buf::of(&d.options),
            tos: d.tos,
            reply_allowed: d.reply_allowed,
            directed_broadcast: d.directed_broadcast,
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

fn from_ip(udp: &mut Engine, input: IpUp<Mem>) {
    let mut one = FromIter(std::iter::once(Up(input)));
    let took = SM::<Up<IpUp<Mem>>>::step(udp, Time(0), &mut one);
    assert!(took.is_some(), "a datagram engine takes every input");
}

pub fn arrive(udp: &mut Engine, d: &Datagram) {
    from_ip(
        udp,
        IpUp::<Mem>::Upward(Upward::Transport {
            protocol: 17,
            d: record(d),
        }),
    );
}

pub fn arrive_icmp(udp: &mut Engine, e: IcmpError<Mem>) {
    from_ip(udp, IpUp::<Mem>::Upward(Upward::Error { protocol: 17, e }));
}

/// A datagram as the application gets it, flattened for the tests.
pub struct Delivered {
    pub handle: Id,
    pub port: fictionet_engine_udp::ReceivePort,
    pub source: Address,
    pub source_port: u16,
    pub destination: Address,
    pub specific_destination: Address,
    pub destination_port: u16,
    pub data: Vec<u8>,
    pub options: Vec<u8>,
    pub tos: Option<u8>,
    pub checksummed: bool,
}

/// What goes up next, flattened: a datagram, or `None` when nothing does.
/// Anything else going up is a fault here.
pub fn up_datagram(udp: &mut Engine) -> Option<Delivered> {
    match Source::<Up<HostUp<Mem>>>::next(udp) {
        Some(Up(HostUp::<Mem>::Held { handle, held: h })) => Some(Delivered {
            handle,
            port: h.port,
            source: h.datagram.addrs.src,
            source_port: h.datagram.src_port.unwrap_or(0),
            destination: h.datagram.addrs.dst,
            specific_destination: h
                .datagram
                .specific_destination
                .expect("a specific destination"),
            destination_port: h.datagram.dst_port,
            data: h.datagram.data.as_ref().to_vec(),
            options: h.options.as_ref().to_vec(),
            tos: h.tos,
            checksummed: h.datagram.checksummed,
        }),
        Some(Up(HostUp::<Mem>::Icmp { .. })) => panic!("expected a datagram, got an ICMP error"),
        Some(Up(HostUp::<Mem>::IpResult { .. })) => {
            panic!("expected a datagram, got a SEND result")
        }
        Some(Up(_)) => panic!("expected a datagram, got an answer"),
        None => None,
    }
}

/// The next datagram going up, which must be for `b`.
pub fn received(udp: &mut Engine, b: &Binding) -> Option<Delivered> {
    let d = up_datagram(udp)?;
    assert_eq!(
        d.handle, b.handle,
        "the datagram is for the port asked about"
    );
    Some(d)
}

/// What goes up next, as it is.
pub fn up(udp: &mut Engine) -> Option<HostUp<Mem>> {
    Source::<Up<HostUp<Mem>>>::next(udp).map(|Up(u)| u)
}

/// An ICMP error from `there` to `here` of type `kind` and code `code`,
/// about a datagram `here` sent `there`, quoting `quoted` after the
/// original IP header.
pub fn icmp_error(
    kind: u8,
    code: u8,
    here: Address,
    there: Address,
    quoted: &[u8],
) -> IcmpError<Mem> {
    let original = if here.is_v4() {
        let mut h = vec![0u8; 20];
        h[0] = 0x45;
        h[9] = 17;
        h[12..16].copy_from_slice(&octets(&here));
        h[16..20].copy_from_slice(&octets(&there));
        h
    } else {
        let mut h = vec![0u8; 40];
        h[0] = 0x60;
        h[6] = 17;
        h[8..24].copy_from_slice(&octets(&here));
        h[24..40].copy_from_slice(&octets(&there));
        h
    };
    IcmpError::<Mem> {
        control: fictionet_interface_datagrams::Control {
            source: there,
            destination: here,
            hop_limit: 64,
            fragment_header: false,
            header: Buf::of(&[]),
            spec_dest: Some(here),
            bytes: Buf::of(&[]),
        },
        protocol: 17,
        original_header: Buf::of(&original),
        quoted: Buf::of(quoted),
        message: fictionet_engine_udp::IcmpMessage {
            kind,
            code,
            rest: [0; 4],
        },
    }
}

pub fn data(r: &Delivered) -> &[u8] {
    &r.data
}

/// The UDP checksum RFC 768 and RFC 8200 8.1 define, computed here word by
/// word from the RFC text, independently of the engine: the one's
/// complement of the one's complement sum of the pseudo-header, the header
/// with a zero checksum field, and the data padded with a zero octet.
pub fn rfc_checksum(source: &Address, destination: &Address, udp: &[u8]) -> u16 {
    let mut words: Vec<u16> = Vec::new();
    let mut push = |bytes: &[u8]| {
        for pair in bytes.chunks(2) {
            let high = u16::from(pair[0]);
            let low = u16::from(*pair.get(1).unwrap_or(&0));
            words.push((high << 8) | low);
        }
    };
    push(&octets(source));
    push(&octets(destination));
    let length = u16::from_be_bytes([udp[4], udp[5]]);
    if source.is_v4() {
        push(&[0, 17]);
        push(&length.to_be_bytes());
    } else {
        push(&u32::from(length).to_be_bytes());
        push(&[0, 0, 0, 17]);
    }
    let mut header = udp[..8].to_vec();
    header[6] = 0;
    header[7] = 0;
    push(&header);
    push(&udp[8..usize::from(length)]);
    let mut sum: u32 = 0;
    for w in words {
        sum += u32::from(w);
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !u16::try_from(sum).expect("folded to 16 bits")
}

/// The checksum field RFC 768 says to transmit: the computed value, or all
/// ones when it computes to zero.
pub fn rfc_field(source: &Address, destination: &Address, udp: &[u8]) -> u16 {
    match rfc_checksum(source, destination, udp) {
        0 => 0xffff,
        x => x,
    }
}

/// A UDP datagram with a correct checksum, built from the RFC.
pub fn build(
    source: &Address,
    destination: &Address,
    ports: (u16, u16),
    payload: &[u8],
) -> Vec<u8> {
    let length = u16::try_from(payload.len() + 8).expect("a UDP length");
    let mut bytes = Vec::with_capacity(payload.len() + 8);
    bytes.extend_from_slice(&ports.0.to_be_bytes());
    bytes.extend_from_slice(&ports.1.to_be_bytes());
    bytes.extend_from_slice(&length.to_be_bytes());
    bytes.extend_from_slice(&[0, 0]);
    bytes.extend_from_slice(payload);
    let field = rfc_field(source, destination, &bytes);
    bytes[6..8].copy_from_slice(&field.to_be_bytes());
    bytes
}

/// The workspace checksum over the same words, for a cross-check of the
/// RFC helper itself.
pub fn codec_checksum(source: &Address, destination: &Address, udp: &[u8]) -> u16 {
    let mut sum = Internet::new();
    sum.run(&octets(source));
    sum.run(&octets(destination));
    let length = u16::from_be_bytes([udp[4], udp[5]]);
    sum.run(&[0, 17]);
    sum.run(&length.to_be_bytes());
    sum.run(&udp[..6]);
    sum.run(&udp[8..usize::from(length)]);
    sum.value()
}

/// A deterministic byte pattern: xorshift, so payloads differ in every
/// position and checksums are not trivially zero.
pub fn pattern(len: usize, seed: u64) -> Vec<u8> {
    let mut x = seed | 1;
    (0..len)
        .map(|_| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x.to_be_bytes()[4]
        })
        .collect()
}
