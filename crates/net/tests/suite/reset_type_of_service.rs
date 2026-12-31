//! A reset that belongs to no connection has the type of service (RFC 791)
//! or the traffic class (RFC 8200) of the segment it answers, as in Linux:
//! `ip_hdr(skb)->tos` in `tcp_v4_send_reset` and `ipv6_get_dsfield` in
//! `tcp_v6_send_reset`. Its ECN bits are zero, as there (`INET_ECN_MASK`).

use core::net::Ipv6Addr;

use fictionet_core::{Address, Cidr};
use fictionet_net::Net;
use fictionet_net::address::HardwareAddress;
use fictionet_net::phy::Medium;
use fictionet_net::time::Instant;

use fictionet_net::socket::tcp::TcpOptions;

use super::accept_wire::{ACK, RST, SYN, Wire};
use super::memory::tcp_of;
use super::pair::{ipv4, ones};

/// The port with a listener. The port after it has none.
const PORT: u16 = 5000;

/// The host `last` of the test's network.
pub fn address(v6: bool, last: u8) -> Address {
    if v6 {
        Address::from(Ipv6Addr::new(0xfd00, 0, 0, 0, 0, 0, 0, u16::from(last)))
    } else {
        Address::V4([10, 0, 0, last])
    }
}

fn octets(address: Address) -> Vec<u8> {
    match address {
        Address::V4(a) => a.to_vec(),
        Address::V6(a) => a.to_vec(),
    }
}

/// The packet in which host 2 sends host 1 a segment with `service`, from the
/// first of the `ports` to the second, with its two `numbers`.
pub fn packet(v6: bool, service: u8, ports: [u16; 2], numbers: [u32; 2], flags: u8) -> Vec<u8> {
    packet_with(v6, service, ports, numbers, flags, &[])
}

/// As `packet`, with `text` in the segment.
pub fn packet_with(
    v6: bool,
    service: u8,
    ports: [u16; 2],
    numbers: [u32; 2],
    flags: u8,
    text: &[u8],
) -> Vec<u8> {
    let (from, to) = (octets(address(v6, 2)), octets(address(v6, 1)));
    let mut segment = Vec::new();
    segment.extend(ports.iter().flat_map(|port| port.to_be_bytes()));
    segment.extend(numbers.iter().flat_map(|number| number.to_be_bytes()));
    segment.extend([0x50, flags, 64, 0, 0, 0, 0, 0]);
    segment.extend(text);
    let len = segment.len() as u8;
    let check = ones(&[&from, &to, &[0, 6, 0, len], &segment]);
    segment[16..18].copy_from_slice(&check.to_be_bytes());
    let mut packet = if v6 {
        let mut head = vec![0x60 | service >> 4, service << 4, 0, 0, 0, len, 6, 64];
        head.extend(from);
        head.extend(to);
        head
    } else {
        let (from, to) = (from.try_into().unwrap(), to.try_into().unwrap());
        let mut head = ipv4(6, 1, 0, from, to, 20 + usize::from(len));
        head[1] = service;
        head[10..12].fill(0);
        let check = ones(&[&head]);
        head[10..12].copy_from_slice(&check.to_be_bytes());
        head
    };
    packet.extend(segment);
    packet
}

/// The type of service and the TCP flags of a packet of host 1.
pub const fn read(v6: bool, packet: &[u8]) -> (u8, u8) {
    if v6 {
        (packet[0] << 4 | packet[1] >> 4, packet[53])
    } else {
        (packet[1], packet[33])
    }
}

/// Host 1 answers a SYN to a closed port, and an ACK to a listener, by a
/// reset with the type of service of each.
fn answers(v6: bool) {
    let mut wire = Wire::new(Medium::Ip);
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .build(&mut wire, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(address(v6, 1), if v6 { 64 } else { 24 }).unwrap()])
        .unwrap();
    let _listener = net
        .listen(PORT, 1, tcp_of(4096), TcpOptions::new())
        .unwrap();
    // An IPv6 address is the host's once its uniqueness test has ended.
    for ms in (0..5000).step_by(100) {
        net.poll(Instant::from_millis(ms), &mut wire);
    }
    wire.tx.clear();
    for (port, flags, reset) in [(PORT + 1, SYN, RST | ACK), (PORT, ACK, RST)] {
        for (service, answered) in [(0, 0), (0xb8, 0xb8), (0x11, 0x10)] {
            wire.rx.push(packet(
                v6,
                service,
                [80, port],
                [1, u32::from(flags & ACK)],
                flags,
            ));
            net.poll(Instant::from_millis(5000), &mut wire);
            let sent: Vec<_> = wire.tx.drain(..).map(|p| read(v6, &p)).collect();
            assert_eq!(sent, [(answered, reset)], "port {port}, {service:#x}");
        }
    }
}

#[test]
fn a_reset_has_the_type_of_service_of_the_segment_it_answers() {
    answers(false);
}

#[test]
fn a_reset_has_the_traffic_class_of_the_segment_it_answers() {
    answers(true);
}
