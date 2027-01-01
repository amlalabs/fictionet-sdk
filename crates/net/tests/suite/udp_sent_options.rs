//! "An application MUST be able to specify IP options to be sent in its UDP datagrams, and UDP
//! MUST pass these options to the IP layer" (RFC 1122 4.1.3.2).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::{Address, Cidr, Time};
use fictionet_net::address::{HardwareAddress, Ipv4Address, Ipv6Address};
use fictionet_net::error::UdpSendError;
use fictionet_net::phy::Medium;
use fictionet_net::socket::udp::{Ipv4Options, Ipv4OptionsError, UdpBuffers, UdpOptions};
use fictionet_net::{Net, OwnedNet, UdpSocket};

use super::accept_wire::{Wire, sum};

const PORT: u16 = 4000;
const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(4096);
const HOST4: [u8; 4] = [10, 0, 0, 1];
const PEER4: [u8; 4] = [10, 0, 0, 9];
const FAR4: [u8; 4] = [10, 0, 7, 7];
const HOST6: [u8; 16] = [0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];
const PEER6: [u8; 16] = [0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9];
/// Router Alert (RFC 2113).
const ROUTER_ALERT: [u8; 4] = [148, 4, 0, 0];

fn with(options: &[u8]) -> UdpOptions {
    UdpOptions::new().ip_options(Ipv4Options::new(options).unwrap())
}

fn host() -> (Wire, OwnedNet) {
    let mut wire = Wire::new(Medium::Ip);
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .udp_capacity(1)
        .build(&mut wire, Time::ZERO)
        .unwrap();
    net.set_ip_addrs(&[
        Cidr::new(Ipv4Address::from(HOST4).into(), 24).unwrap(),
        Cidr::new(Ipv6Address::from(HOST6).into(), 64).unwrap(),
    ])
    .unwrap();
    (wire, net)
}

/// The one packet that `socket` puts on the wire for `data` to `to`, at 5 ms.
fn sent(
    wire: &mut Wire,
    net: &mut OwnedNet,
    socket: &UdpSocket,
    data: &[u8],
    to: Address,
) -> Vec<u8> {
    wire.tx.clear();
    net.udp_mut(socket).send_to(data, (to, 5000)).unwrap();
    net.poll(Time::from_millis(5), wire);
    assert_eq!(wire.tx.len(), 1);
    wire.tx.remove(0)
}

/// Checks an IPv4 packet whose header has `options`, and a UDP checksum that covers
/// `destination`.
fn check4(packet: &[u8], options: &[u8], destination: [u8; 4], data: &[u8]) {
    let head = 20 + options.len();
    assert_eq!(packet[0], 0x40 | (head / 4) as u8);
    assert_eq!(packet.len(), head + 8 + data.len());
    assert_eq!(packet[2..4], (packet.len() as u16).to_be_bytes());
    assert_eq!(packet[16..20], PEER4);
    assert_eq!(&packet[20..head], options);
    assert_eq!(sum(&[&packet[..head]]), 0, "the header checksum");
    let udp = &packet[head..];
    assert_eq!(&udp[8..], data);
    let tail = [0, 17, udp[4], udp[5]];
    assert_eq!(
        sum(&[&HOST4, &destination, &tail, udp]),
        0,
        "the UDP checksum"
    );
}

#[test]
fn the_options_of_a_socket_go_with_its_datagrams() {
    let (mut wire, mut net) = host();
    let socket = net.bind_udp(PORT, UDP, with(&ROUTER_ALERT)).unwrap();
    let options = net.udp(&socket).options().unwrap();
    assert_eq!(options.get_ip_options().bytes(), ROUTER_ALERT);
    let packet = sent(&mut wire, &mut net, &socket, b"alert", Address::V4(PEER4));
    check4(&packet, &ROUTER_ALERT, PEER4, b"alert");

    // Zeros end the header on a 32-bit boundary (RFC 791 3.1).
    net.udp_mut(&socket)
        .set_options(with(&[1, 148, 4, 0, 0]))
        .unwrap();
    let packet = sent(&mut wire, &mut net, &socket, b"padded", Address::V4(PEER4));
    check4(&packet, &[1, 148, 4, 0, 0, 0, 0, 0], PEER4, b"padded");

    net.udp_mut(&socket).set_options(UdpOptions::new()).unwrap();
    let packet = sent(&mut wire, &mut net, &socket, b"plain", Address::V4(PEER4));
    check4(&packet, &[], PEER4, b"plain");
}

/// "the next address in the source route replaces the address in the destination address field"
/// (RFC 791 3.1), so the receiver sums the last one.
#[test]
fn the_checksum_covers_the_end_of_a_source_route() {
    let (mut wire, mut net) = host();
    let mut route = [131, 7, 4, 0, 0, 0, 0, 0];
    route[3..7].copy_from_slice(&FAR4);
    let socket = net.bind_udp(PORT, UDP, with(&route)).unwrap();
    let packet = sent(&mut wire, &mut net, &socket, b"far", Address::V4(PEER4));
    check4(&packet, &route, FAR4, b"far");

    // Its pointer is past its end, so the header names the last address already.
    route[2] = 8;
    net.udp_mut(&socket).set_options(with(&route)).unwrap();
    let packet = sent(&mut wire, &mut net, &socket, b"used up", Address::V4(PEER4));
    check4(&packet, &route, PEER4, b"used up");
}

/// "The originating host MUST record a timestamp in a Timestamp option whose Internet address
/// fields are not pre-specified or whose first pre-specified address is the host's interface
/// address" (RFC 1122 3.2.1.8 (e)). The high bit says that the time is not that of day.
#[test]
fn the_host_stamps_a_timestamp_option() {
    let (mut wire, mut net) = host();
    let stamp = [0x80, 0, 0, 5];
    let socket = net.bind_udp(PORT, UDP, UdpOptions::new()).unwrap();
    let pair = |a: [u8; 4], t: [u8; 4]| [a, t].concat();
    for (given, on_the_wire) in [
        (
            [&[68, 12, 5, 0][..], &[0; 8]].concat(),
            [&[68, 12, 9, 0][..], &stamp, &[0; 4]].concat(),
        ),
        (
            [&[68, 12, 5, 1][..], &[0; 8]].concat(),
            [&[68, 12, 13, 1][..], &pair(HOST4, stamp)].concat(),
        ),
        (
            [&[68, 12, 5, 3][..], &pair(HOST4, [0; 4])].concat(),
            [&[68, 12, 13, 3][..], &pair(HOST4, stamp)].concat(),
        ),
        (
            [&[68, 12, 5, 3][..], &pair(FAR4, [0; 4])].concat(),
            [&[68, 12, 5, 3][..], &pair(FAR4, [0; 4])].concat(),
        ),
        // No room: the overflow count says so (RFC 791 3.1).
        (vec![68, 4, 5, 0], vec![68, 4, 5, 0x10]),
    ] {
        net.udp_mut(&socket).set_options(with(&given)).unwrap();
        let packet = sent(&mut wire, &mut net, &socket, b"when", Address::V4(PEER4));
        check4(&packet, &on_the_wire, PEER4, b"when");
    }
}

/// What no datagram may carry never becomes a setting, and the program learns why.
#[test]
fn options_that_no_datagram_may_carry_are_refused() {
    use Ipv4OptionsError::{Invalid, NoRoomForTime, TooLong};
    assert_eq!(Ipv4Options::new(&[1; 40]).unwrap().bytes(), [1; 40]);
    // An option of two octets, of a type without a meaning, at the end of a full header.
    let mut full = [1; 40];
    full[38..].copy_from_slice(&[200, 2]);
    assert_eq!(Ipv4Options::new(&full).unwrap().bytes(), full);
    for (options, why) in [
        (&[1; 41][..], TooLong),
        (&[131, 7, 4, 10, 0, 7, 7, 137, 7, 4, 10, 0, 7, 7], Invalid), // two source routes
        (&[7, 3, 4, 7, 3, 4], Invalid),                               // two Record Routes
        (&[148, 5, 0, 0, 0], Invalid), // a Router Alert of five octets
        (&[148], Invalid),             // no length
        (&[1, 0, 5, 5], Invalid),      // "The padding is zero" (RFC 791 3.1)
        (&[68, 8, 5, 1, 0, 0, 0, 0], NoRoomForTime), // the pair it asks for takes eight
        (&[68, 4, 5, 0xf0], NoRoomForTime), // no count left for one more host
    ] {
        assert_eq!(Ipv4Options::new(options), Err(why), "{options:?}");
    }
}

/// They take their room from the datagram and from the send buffer.
#[test]
fn options_count_in_the_length_and_in_the_send_buffer() {
    let (mut wire, mut net) = host();
    let socket = net.bind_udp(PORT, UDP, with(&ROUTER_ALERT)).unwrap();
    let to = (Address::V4(PEER4), 5000);
    let most = 1500 - 20 - 4 - 8;
    assert_eq!(
        net.udp_mut(&socket).send_to(&vec![7; most + 1], to),
        Err(UdpSendError::TooLarge)
    );
    let packet = sent(&mut wire, &mut net, &socket, &vec![7; most], to.0);
    check4(&packet, &ROUTER_ALERT, PEER4, &vec![7; most]);

    // Two datagrams of `most` octets leave 4096 - 2 * (4 + most) = 1152 octets.
    for (left, why) in [(1149, Err(UdpSendError::WouldBlock)), (1148, Ok(()))] {
        let (_, mut net) = host();
        let socket = net.bind_udp(PORT, UDP, with(&ROUTER_ALERT)).unwrap();
        for _ in 0..2 {
            net.udp_mut(&socket).send_to(&vec![7; most], to).unwrap();
        }
        assert_eq!(
            net.udp(&socket).status().unwrap().send_queue,
            2 * (4 + most)
        );
        let last = net.udp_mut(&socket).send_to(&vec![7; left], to);
        assert_eq!(last, why);
    }
}

/// They are options of IPv4: a program that would send them over IPv6 is told so, and nothing
/// goes without them.
#[test]
fn options_go_with_ipv4_destinations_only() {
    let (mut wire, mut net) = host();
    let socket = net.bind_udp(PORT, UDP, with(&ROUTER_ALERT)).unwrap();
    let six = (Address::V6(PEER6), 5000);
    let mut udp = net.udp_mut(&socket);
    assert_eq!(udp.send_to(b"six", six), Err(UdpSendError::Unaddressable));
    assert_eq!(udp.reserve(3, six), Err(UdpSendError::Unaddressable));
    assert_eq!(udp.commit(), Err(UdpSendError::InvalidCount));
    let room = udp.send_to_with(3, six, |_| Some(()));
    assert_eq!(room, Err(UdpSendError::Unaddressable));
    assert_eq!(udp.status().unwrap().send_queue, 0);
    net.poll(Time::from_millis(5), &mut wire);
    assert_eq!(wire.tx, Vec::<Vec<u8>>::new());

    let packet = sent(&mut wire, &mut net, &socket, b"four", Address::V4(PEER4));
    check4(&packet, &ROUTER_ALERT, PEER4, b"four");
    net.udp_mut(&socket).set_options(UdpOptions::new()).unwrap();
    let packet = sent(&mut wire, &mut net, &socket, b"six", Address::V6(PEER6));
    assert_eq!((packet[0] >> 4, packet[6]), (6, 17));
    assert_eq!(&packet[48..], b"six");
}
