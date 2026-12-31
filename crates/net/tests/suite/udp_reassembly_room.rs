//! IPv4 and IPv6 datagrams that come in fragments, more of them at once than IP
//! has places to reassemble in: the one whose first fragment came earliest is
//! given up for a new one, and the others can still complete.

use fictionet_core::{Address, Cidr};
use fictionet_net::Net;
use fictionet_net::address::{HardwareAddress, Ipv6Address};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;

const UDP: UdpBuffers = super::memory::udp_of(4, 8192);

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
        for pair in bytes.as_chunks::<2>().0 {
            sum += u32::from(u16::from_be_bytes([pair[0], pair[1]]));
        }
    }
    while (sum >> 16) != 0 {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

/// The first or the last half of IPv4 UDP datagram `id`, 16 octets to `PORT`
/// with no checksum: 8 octets of header, then 8 of `id`.
fn half4(id: u8, last: bool) -> Vec<u8> {
    let mut packet = vec![
        0x45, 0, 0, 28, 0, id, 0x20, 0, 64, 17, 0, 0, 10, 0, 0, 2, 10, 0, 0, 1,
    ];
    if last {
        packet[6..8].copy_from_slice(&[0, 1]);
        packet.extend_from_slice(&[id; 8]);
    } else {
        packet.extend_from_slice(&[0x13, 0x88, (PORT >> 8) as u8, PORT as u8, 0, 16, 0, 0]);
    }
    let sum = ones_complement(&[&packet[..20]]);
    packet[10..12].copy_from_slice(&sum.to_be_bytes());
    packet
}

/// The first or the last half of IPv6 UDP datagram `id`, 16 octets to `PORT`
/// with a valid UDP checksum: 8 octets of header, then 8 of `id`.
fn half6(id: u8, last: bool) -> Vec<u8> {
    let mut udp = [
        0x13,
        0x88,
        (PORT >> 8) as u8,
        PORT as u8,
        0,
        16,
        0,
        0,
        id,
        id,
        id,
        id,
        id,
        id,
        id,
        id,
    ];
    let pseudo_tail = [0, 0, 0, 16, 0, 0, 0, 17];
    let raw = ones_complement(&[&SRC6, &DST6, &pseudo_tail, &udp]);
    let checksum = if raw == 0 { 0xffff } else { raw };
    udp[6..8].copy_from_slice(&checksum.to_be_bytes());

    let mut packet = Vec::with_capacity(56);
    packet.extend_from_slice(&[0x60, 0, 0, 0, 0, 16, 44, 64]);
    packet.extend_from_slice(&SRC6);
    packet.extend_from_slice(&DST6);
    let offset_and_flags = if last { [0, 8] } else { [0, 1] };
    packet.extend_from_slice(&[17, 0, offset_and_flags[0], offset_and_flags[1], 0, 0, 0, id]);
    if last {
        packet.extend_from_slice(&udp[8..]);
    } else {
        packet.extend_from_slice(&udp[..8]);
    }
    packet
}

/// The datagrams the socket reads when the first halves of datagrams 1 to 6
/// come, `step_us` apart, and then the last half of 5.
fn read_after_six(six: bool, step_us: i64) -> Vec<Vec<u8>> {
    let mut wire = Wire {
        waiting: None,
        frame: Vec::new(),
    };
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .build(&mut wire, Instant::ZERO)
        .unwrap();
    let cidr = if six {
        Cidr::new(
            Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 1)),
            64,
        )
        .unwrap()
    } else {
        Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap()
    };
    net.set_ip_addrs(&[cidr]).unwrap();
    let socket = net.bind_udp(PORT, UDP, UdpOptions::new()).unwrap();
    let make = |id, last| {
        if six {
            half6(id, last)
        } else {
            half4(id, last)
        }
    };
    let packets = (1..=6).map(|id| make(id, false)).chain([make(5, true)]);
    for (n, packet) in packets.enumerate() {
        wire.waiting = Some(packet);
        let _ = net.poll(Instant::from_micros(1_000 + step_us * n as i64), &mut wire);
        assert!(wire.waiting.is_none(), "packet {n} was taken");
    }
    let mut read = Vec::new();
    let mut buffer = [0; 64];
    while let Ok((len, _)) = net.udp_mut(&socket).recv_from(&mut buffer) {
        read.push(buffer[..len].to_vec());
    }
    read
}

/// IPv4 datagrams 1 to 4 fill the four places; 5 takes the place of 1 and 6
/// that of 2, so 5 completes.
#[test]
fn the_newest_ipv4_datagram_is_kept_when_they_come_milliseconds_apart() {
    assert_eq!(read_after_six(false, 1_000), [vec![5; 8]]);
}

/// The same IPv4 datagrams arriving within one millisecond.
#[test]
fn the_newest_ipv4_datagram_is_kept_when_they_come_within_a_millisecond() {
    assert_eq!(read_after_six(false, 100), [vec![5; 8]]);
}

/// IPv6 datagrams 1 to 4 fill the four places; 5 takes the place of 1 and 6
/// that of 2, so 5 completes.
#[test]
fn the_newest_ipv6_datagram_is_kept_when_they_come_milliseconds_apart() {
    assert_eq!(read_after_six(true, 1_000), [vec![5; 8]]);
}

/// The same IPv6 datagrams arriving within one millisecond.
#[test]
fn the_newest_ipv6_datagram_is_kept_when_they_come_within_a_millisecond() {
    assert_eq!(read_after_six(true, 100), [vec![5; 8]]);
}
