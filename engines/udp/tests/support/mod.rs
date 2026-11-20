//! What the differential tests share: a host with a list of addresses and
//! path sizes, an engine built over it, and the calls that drive the
//! engine through its public interface the way a host does.

#![allow(dead_code)]

use fictionet_codec::checksum::Internet;
use fictionet_codec::parse::Bytewise;
use fictionet_core::{Down, FromIter, Room, SM, Source, Stream, Time, Up};
use fictionet_engine_udp::{
    Address, Answer, BindError, Binding, Command, Config, Datagram, Delivery, IcmpError, Ip,
    IpInput, IpOutput, Outgoing, Received, Send, SendError, Udp,
};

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

pub type Engine = Udp<Host, Vec<u8>, 16, 64>;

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

pub fn engine_with(host: Host, config: Config) -> Engine {
    Udp::new(config, host, &mut Stream::new([7; 32])).expect("valid settings")
}

/// Gives one command and takes its answer, if it has one.
pub fn command<P: Ip, const N: usize, const M: usize>(
    udp: &mut Udp<P, Vec<u8>, N, M>,
    c: Command<Vec<u8>>,
) -> Option<Answer> {
    let mut one = FromIter(std::iter::once(Down(c)));
    let took = SM::<Down<Command<Vec<u8>>>>::step(udp, Time(0), &mut one);
    assert!(took.is_some(), "the engine takes a command when none waits");
    udp.answer()
}

pub fn bind<P: Ip, const N: usize, const M: usize>(
    udp: &mut Udp<P, Vec<u8>, N, M>,
    address: Option<Address>,
    port: u16,
) -> Result<Binding, BindError> {
    match command(udp, Command::Bind { address, port }) {
        Some(Answer::Bound {
            address: asked,
            port: wanted,
            result,
        }) => {
            assert_eq!(wanted, port, "the answer names the port asked for");
            assert_eq!(
                asked.is_some(),
                address.is_some(),
                "the answer names the address asked for"
            );
            if let Ok(b) = &result {
                assert_eq!(b.address, address, "the binding has the address asked for");
                if port != 0 {
                    assert_eq!(b.port, port);
                }
            }
            result
        }
        _ => panic!("a bind is answered"),
    }
}

pub fn request(from: Binding, to: Address, port: u16, data: &[u8]) -> Send<Vec<u8>> {
    Send {
        binding: from,
        source: None,
        destination: to,
        destination_port: port,
        payload: data.to_vec(),
        options: Vec::new(),
        ttl: None,
        tos: None,
        dont_fragment: false,
        checksum: true,
    }
}

pub fn send<P: Ip, const N: usize, const M: usize>(
    udp: &mut Udp<P, Vec<u8>, N, M>,
    s: Send<Vec<u8>>,
) -> Result<Address, SendError> {
    match command(udp, Command::Send(s)) {
        Some(Answer::Sent(result)) => result,
        _ => panic!("a send is answered"),
    }
}

/// The next thing the engine gives IP other than a release, if any. A
/// release only tells IP that the engine is done with a datagram's
/// buffer, and IP takes it at once.
pub fn next_out<P: Ip, const N: usize, const M: usize>(
    udp: &mut Udp<P, Vec<u8>, N, M>,
) -> Option<IpOutput<Vec<u8>>> {
    loop {
        match Source::<Down<IpOutput<Vec<u8>>>>::next(udp) {
            Some(Down(IpOutput::Release)) => {}
            other => return other.map(|Down(o)| o),
        }
    }
}

/// IP takes a waiting verdict before it gives the next datagram, as the
/// engine asks (a step takes no datagram while a verdict waits). Only a
/// release may wait here: a test that leaves a report or a send for IP
/// takes it before the next arrival.
fn take_release<P: Ip, const N: usize, const M: usize>(udp: &mut Udp<P, Vec<u8>, N, M>) {
    if Room::<Up<IpInput<Vec<u8>>>>::room(udp) {
        return;
    }
    match Source::<Down<IpOutput<Vec<u8>>>>::next(udp) {
        Some(Down(IpOutput::Release)) => {}
        Some(_) => panic!("a report or send waits for IP before the next arrival"),
        None => panic!("no room, yet nothing waits for IP"),
    }
}

/// The next request for IP, which must be a send.
pub fn outgoing<P: Ip, const N: usize, const M: usize>(
    udp: &mut Udp<P, Vec<u8>, N, M>,
) -> Outgoing<Vec<u8>> {
    match next_out(udp) {
        Some(IpOutput::Send(o)) => o,
        Some(IpOutput::PortUnreachable(_)) => panic!("expected a send, got a report"),
        Some(IpOutput::Advise(_)) => panic!("expected a send, got advice"),
        Some(IpOutput::Release) => panic!("expected a send, got a release"),
        None => panic!("expected a send, got nothing"),
    }
}

/// The UDP datagram an outgoing send puts on the wire: header and data.
pub fn wire(o: &Outgoing<Vec<u8>>) -> Vec<u8> {
    let mut bytes = o.header.to_vec();
    bytes.extend_from_slice(&o.payload);
    bytes
}

pub const fn datagram(source: Address, destination: Address, bytes: Vec<u8>) -> Datagram<Vec<u8>> {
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

pub fn arrive<P: Ip, const N: usize, const M: usize>(
    udp: &mut Udp<P, Vec<u8>, N, M>,
    d: Datagram<Vec<u8>>,
) {
    take_release(udp);
    let mut one = FromIter(std::iter::once(Up(IpInput::Datagram(d))));
    let took = SM::<Up<IpInput<Vec<u8>>>>::step(udp, Time(0), &mut one);
    assert!(took.is_some(), "a datagram engine takes every input");
}

pub fn arrive_icmp<P: Ip, const N: usize, const M: usize>(
    udp: &mut Udp<P, Vec<u8>, N, M>,
    e: IcmpError<Vec<u8>>,
) {
    take_release(udp);
    let mut one = FromIter(std::iter::once(Up(IpInput::Icmp(e))));
    let took = SM::<Up<IpInput<Vec<u8>>>>::step(udp, Time(0), &mut one);
    assert!(took.is_some(), "a datagram engine takes every input");
}

pub fn received<P: Ip, const N: usize, const M: usize>(
    udp: &mut Udp<P, Vec<u8>, N, M>,
    b: &Binding,
) -> Option<Received<Vec<u8>>> {
    match udp.read(b) {
        Some(Delivery::Datagram(r)) => Some(r),
        Some(Delivery::IcmpError(_)) => panic!("expected a datagram, got an ICMP report"),
        None => None,
    }
}

pub fn data(r: &Received<Vec<u8>>) -> &[u8] {
    &r.bytes[r.data.start..r.data.end]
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
