//! The longest UDP datagram of each family comes in fragments over a link of
//! 1500 octets and is read whole: 65,507 octets of data over IPv4 (RFC 768
//! with RFC 791's Total Length of 65,535) and 65,527 over IPv6 (RFC 8200
//! section 3, Payload Length).

use fictionet_core::{Address, Cidr};
use fictionet_net::address::HardwareAddress;
use fictionet_net::memory::{message_arena, reassembly_arena};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::time::Instant;
use fictionet_net::{Limits, Net};

/// Gives the one packet it holds to the network; what the network sends is
/// not kept.
struct Wire {
    waiting: Option<Vec<u8>>,
    frame: Vec<u8>,
}

impl Device for Wire {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.frame = self.waiting.take()?;
        Some(&self.frame)
    }

    fn release(&mut self) {}

    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }

    fn send(&mut self) {}

    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            ..DeviceCapabilities::default()
        }
    }
}

const PORT: u16 = 4000;
const SRC6: [u8; 16] = [0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2];
const DST6: [u8; 16] = [0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];

fn ones_complement(chunks: &[&[u8]]) -> u16 {
    let mut sum = 0u32;
    for bytes in chunks {
        let (pairs, odd) = bytes.as_chunks::<2>();
        for pair in pairs {
            sum += u32::from(u16::from_be_bytes(*pair));
        }
        if let [last] = odd {
            sum += u32::from(*last) << 8;
        }
        sum = (sum & 0xffff) + (sum >> 16);
    }
    while (sum >> 16) != 0 {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

/// `count` octets that differ from place to place.
fn data(count: usize) -> Vec<u8> {
    (0..count).map(|i| (i * 31 + i / 251) as u8).collect()
}

/// A UDP datagram to `PORT` with `data`, its checksum left to the caller.
fn udp(data: &[u8]) -> Vec<u8> {
    let length = (8 + data.len()) as u16;
    let mut datagram = vec![0x13, 0x88, (PORT >> 8) as u8, PORT as u8];
    datagram.extend_from_slice(&length.to_be_bytes());
    datagram.extend_from_slice(&[0, 0]);
    datagram.extend_from_slice(data);
    datagram
}

/// IPv4 fragments of 1500 octets at most that carry `data` in one UDP
/// datagram with no checksum.
fn fragments4(data: &[u8]) -> Vec<Vec<u8>> {
    let datagram = udp(data);
    let mut packets = Vec::new();
    for (n, piece) in datagram.chunks(1480).enumerate() {
        let more = (n + 1) * 1480 < datagram.len();
        let offset = (n * 1480 / 8) as u16 | if more { 0x2000 } else { 0 };
        let mut packet = vec![0x45, 0];
        packet.extend_from_slice(&((20 + piece.len()) as u16).to_be_bytes());
        packet.extend_from_slice(&[0, 7]);
        packet.extend_from_slice(&offset.to_be_bytes());
        packet.extend_from_slice(&[64, 17, 0, 0, 10, 0, 0, 2, 10, 0, 0, 1]);
        let sum = ones_complement(&[&packet]);
        packet[10..12].copy_from_slice(&sum.to_be_bytes());
        packet.extend_from_slice(piece);
        packets.push(packet);
    }
    packets
}

/// IPv6 fragments of 1500 octets at most that carry `data` in one UDP
/// datagram.
fn fragments6(data: &[u8]) -> Vec<Vec<u8>> {
    let mut datagram = udp(data);
    let length = (datagram.len() as u32).to_be_bytes();
    let raw = ones_complement(&[&SRC6, &DST6, &length, &[0, 0, 0, 17], &datagram]);
    let checksum = if raw == 0 { 0xffff } else { raw };
    datagram[6..8].copy_from_slice(&checksum.to_be_bytes());
    let mut packets = Vec::new();
    for (n, piece) in datagram.chunks(1448).enumerate() {
        let more = (n + 1) * 1448 < datagram.len();
        let offset = (n * 1448) as u16 | u16::from(more);
        let mut packet = vec![0x60, 0, 0, 0];
        packet.extend_from_slice(&((8 + piece.len()) as u16).to_be_bytes());
        packet.extend_from_slice(&[44, 64]);
        packet.extend_from_slice(&SRC6);
        packet.extend_from_slice(&DST6);
        packet.extend_from_slice(&[17, 0]);
        packet.extend_from_slice(&offset.to_be_bytes());
        packet.extend_from_slice(&[0, 0, 0, 7]);
        packet.extend_from_slice(piece);
        packets.push(packet);
    }
    packets
}

/// What the socket reads after `packets` came, one a poll. The network holds
/// its reassembly arena inline and is larger than a test thread's stack, so
/// it is made on a thread with more.
#[expect(
    clippy::large_stack_frames,
    reason = "the network holds an arena for the longest datagram inline"
)]
fn read_after(cidr: Cidr, packets: Vec<Vec<u8>>) -> Option<Vec<u8>> {
    let run = move || {
        let mut wire = Wire {
            waiting: None,
            frame: Vec::new(),
        };
        let limits = Limits::new()
            .tcp_sockets(0)
            .udp_sockets(1)
            .udp_datagrams(1)
            .udp_queue_bytes(1 << 17);
        let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1), limits)
            .ip_arenas::<{ reassembly_arena(65_575) }, { message_arena(65_575, 4) }>()
            .build(&mut wire, Instant::ZERO)
            .unwrap();
        net.set_ip_addrs(&[cidr]).unwrap();
        let socket = net.bind_udp(PORT).unwrap();
        for (n, packet) in packets.into_iter().enumerate() {
            wire.waiting = Some(packet);
            let _ = net.poll(Instant::from_micros(1_000 + n as i64), &mut wire);
            assert!(wire.waiting.is_none(), "packet {n} was taken");
        }
        let mut buffer = vec![0; 65_535];
        let (len, _) = net.udp_mut(&socket).recv_from(&mut buffer).ok()?;
        buffer.truncate(len);
        Some(buffer)
    };
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap()
}

/// A datagram one block of eight under the longest that a slot held before
/// the longest one did: the control for the fragments this file builds.
#[test]
fn an_ipv4_datagram_of_65464_octets_in_fragments_is_read() {
    let data = data(65_464);
    let cidr = Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap();
    assert!(read_after(cidr, fragments4(&data)).is_some_and(|read| read == data));
}

#[test]
fn the_longest_ipv4_datagram_in_fragments_is_read() {
    let data = data(65_507);
    let cidr = Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap();
    assert!(read_after(cidr, fragments4(&data)).is_some_and(|read| read == data));
}

#[test]
fn an_ipv6_datagram_of_65464_octets_in_fragments_is_read() {
    let data = data(65_464);
    let cidr = Cidr::new(Address::V6(DST6), 64).unwrap();
    assert!(read_after(cidr, fragments6(&data)).is_some_and(|read| read == data));
}

#[test]
fn the_longest_ipv6_datagram_in_fragments_is_read() {
    let data = data(65_527);
    let cidr = Cidr::new(Address::V6(DST6), 64).unwrap();
    assert!(read_after(cidr, fragments6(&data)).is_some_and(|read| read == data));
}

/// Fragments that complete to 65,548 octets with their header, more than
/// Total Length can say (RFC 791 section 3.1): nothing is read of them, and
/// the datagram that comes in fragments after them is.
#[test]
fn an_ipv4_datagram_longer_than_total_length_is_dropped() {
    let after = data(3_000);
    let cidr = Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap();
    let mut packets = fragments4(&data(65_520));
    packets.extend(fragments4(&after));
    assert!(read_after(cidr, packets).is_some_and(|read| read == after));
}
