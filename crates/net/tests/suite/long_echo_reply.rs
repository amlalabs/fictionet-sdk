//! An Echo Request whose reply is longer than its path carries whole is
//! answered with all its data, in fragments (RFC 4443 section 4.2: "The data
//! received in the ICMPv6 Echo Request message MUST be returned entirely and
//! unmodified"; RFC 1122 section 3.2.2.6). Through public calls alone.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::ops::RangeInclusive;

use fictionet_core::{Address, Cidr};
use fictionet_net::Net;
use fictionet_net::memory::{message_arena, reassembly_arena};
use fictionet_net::socket::Endpoint;
use fictionet_net::time::Instant;
use fictionet_net::wire::HardwareAddress;

use super::memory::net_sized;
use super::udp_path_mtu::{
    Host, LOCAL4, LOCAL6, REMOTE_PORT, REMOTE4, REMOTE6, Wire, fold, sum, too_big,
};

/// An Echo Request of `data` from the peer to the host.
fn echo_request(data: &[u8]) -> Vec<u8> {
    let mut icmp = vec![128, 0, 0, 0, 0, 7, 0, 1];
    icmp.extend_from_slice(data);
    let mut p = vec![0x60, 0, 0, 0];
    p.extend_from_slice(&(icmp.len() as u16).to_be_bytes());
    p.extend_from_slice(&[58, 64]);
    p.extend_from_slice(&REMOTE6.to_be_bytes());
    p.extend_from_slice(&LOCAL6.to_be_bytes());
    let pseudo = sum(&p[8..40], icmp.len() as u32 + 58);
    let checksum = fold(sum(&icmp, pseudo));
    icmp[2..4].copy_from_slice(&checksum.to_be_bytes());
    p.extend_from_slice(&icmp);
    p
}

/// The payload of the one datagram `packets` carry, whole or in fragments
/// in order.
fn payload(packets: &[Vec<u8>]) -> Vec<u8> {
    let mut whole = Vec::new();
    for p in packets {
        if p[6] == 44 {
            let field = u16::from_be_bytes([p[42], p[43]]);
            assert_eq!(usize::from(field & 0xfff8), whole.len(), "no gap");
            whole.extend_from_slice(&p[48..]);
        } else {
            whole.extend_from_slice(&p[40..]);
        }
    }
    whole
}

#[test]
fn an_echo_over_a_narrower_ipv6_path_is_answered_whole() {
    let local = Address::V6(LOCAL6.to_be_bytes());
    let mut host = Host::new(Cidr::new(local, 64).unwrap());
    let to = Endpoint::new(Address::V6(REMOTE6.to_be_bytes()), REMOTE_PORT);
    let sent = host.send(to, 1400);
    host.arrive(too_big(&sent, 1300));

    for len in [1252, 1253, 1400, 1452] {
        let data: Vec<u8> = (0..len).map(|i| i as u8).collect();
        host.arrive(echo_request(&data));
        let packets: Vec<Vec<u8>> = host.outbound.borrow_mut().drain(..).collect();
        assert!(!packets.is_empty(), "{len} octets get no reply");
        assert!(packets.iter().all(|p| p.len() <= 1300), "the path's MTU");
        let reply = payload(&packets);
        assert_eq!(reply[0], 129);
        assert_eq!(&reply[8..], data, "{len} octets");
    }
}

/// `message`, an ICMP message to `LOCAL4`, in fragments of `piece` octets.
fn fragments4(message: &[u8], piece: usize) -> Vec<Vec<u8>> {
    let count = message.len().div_ceil(piece);
    let fragment = |(i, data): (usize, &[u8])| {
        let more = if i + 1 < count { 0x2000 } else { 0 };
        let mut p = vec![0x45, 0];
        p.extend_from_slice(&(20 + data.len() as u16).to_be_bytes());
        p.extend_from_slice(&[0, 9]);
        p.extend_from_slice(&((i * piece / 8) as u16 | more).to_be_bytes());
        p.extend_from_slice(&[64, 1, 0, 0]);
        p.extend_from_slice(&REMOTE4.to_bits().to_be_bytes());
        p.extend_from_slice(&LOCAL4.to_bits().to_be_bytes());
        let checksum = fold(sum(&p, 0));
        p[10..12].copy_from_slice(&checksum.to_be_bytes());
        p.extend_from_slice(data);
        p
    };
    message.chunks(piece).enumerate().map(fragment).collect()
}

/// What a host with arenas of `R` and `MB` octets on a link of `mtu` sends
/// to an IPv4 Echo Request of `count` octets of data in fragments of `piece`
/// octets: the data asked for, and the packets.
fn reply4<const R: usize, const MB: usize>(
    mtu: usize,
    count: usize,
    piece: usize,
) -> (Vec<u8>, Vec<Vec<u8>>) {
    let mut wire = Wire {
        rx: Default::default(),
        tx: Default::default(),
        frame: Vec::new(),
        mtu,
    };
    let now = Instant::from_millis(0);
    let mut net = Net::builder(
        HardwareAddress::Ip,
        super::secrets_of(1, 1),
        net_sized(1, 4096, 1, 4, 8192),
    )
    .ip_arenas::<R, MB>()
    .build(&mut wire, now)
    .unwrap();
    let local = Cidr::new(Address::from(LOCAL4), 24).unwrap();
    net.set_ip_addrs(&[local]).unwrap();

    let data: Vec<u8> = (0..count).map(|i| i as u8).collect();
    let mut request = vec![8, 0, 0, 0, 0, 7, 0, 1];
    request.extend_from_slice(&data);
    let checksum = fold(sum(&request, 0));
    request[2..4].copy_from_slice(&checksum.to_be_bytes());
    wire.rx.borrow_mut().extend(fragments4(&request, piece));
    let _ = net.poll(now, &mut wire);

    let packets = wire.tx.borrow_mut().drain(..).collect();
    (data, packets)
}

/// A host whose arenas are made for a narrow link still reassembles a
/// datagram of 576 octets there (RFC 1122 section 3.3.2), and answers an
/// Echo Request of that length with all its data.
#[test]
fn a_reassembled_echo_longer_than_the_link_carries_is_answered_whole() {
    const MTU: usize = 100;
    const R: usize = reassembly_arena(MTU);
    const MB: usize = message_arena(MTU);
    let (data, packets) = reply4::<R, MB>(MTU, 548, 80);
    assert!(packets.iter().all(|p| p.len() <= MTU), "the link\x27s MTU");
    let reply: Vec<u8> = packets.iter().flat_map(|p| p[20..].to_vec()).collect();
    assert_eq!(reply.len(), 556, "in {} packets", packets.len());
    assert_eq!((reply[0], &reply[8..]), (0, &data[..]));
}

/// `packet`, an IPv6 packet with no extension header, in fragments of
/// `piece` octets of its payload (RFC 8200 section 4.5).
fn fragments6(packet: &[u8], piece: usize) -> Vec<Vec<u8>> {
    let payload = &packet[40..];
    let count = payload.len().div_ceil(piece);
    let fragment = |(i, data): (usize, &[u8])| {
        let mut p = packet[..40].to_vec();
        p[4..6].copy_from_slice(&(8 + data.len() as u16).to_be_bytes());
        p[6] = 44;
        let field = (i * piece) as u16 | u16::from(i + 1 < count);
        p.extend_from_slice(&[packet[6], 0]);
        p.extend_from_slice(&field.to_be_bytes());
        p.extend_from_slice(&[0, 0, 0, 9]);
        p.extend_from_slice(data);
        p
    };
    payload.chunks(piece).enumerate().map(fragment).collect()
}

/// What a host with arenas of `R` and `MB` octets on a link of `mtu` sends
/// to a fragmented Echo Request of each of `lengths` octets, as long as it
/// is once reassembled: the data asked for, and the packets.
fn replies<const R: usize, const MB: usize>(
    mtu: usize,
    lengths: RangeInclusive<usize>,
) -> Vec<(Vec<u8>, Vec<Vec<u8>>)> {
    let mut wire = Wire {
        rx: Default::default(),
        tx: Default::default(),
        frame: Vec::new(),
        mtu,
    };
    let now = Instant::from_millis(0);
    let mut net = Net::builder(
        HardwareAddress::Ip,
        super::secrets_of(1, 1),
        net_sized(1, 4096, 1, 4, 8192),
    )
    .ip_arenas::<R, MB>()
    .build(&mut wire, now)
    .unwrap();
    let local = Address::V6(LOCAL6.to_be_bytes());
    net.set_ip_addrs(&[Cidr::new(local, 64).unwrap()]).unwrap();
    let _ = net.poll(now, &mut wire);
    wire.tx.borrow_mut().clear();

    let mut answer = |len: usize| {
        let data: Vec<u8> = (0..len - 48).map(|i| i as u8).collect();
        let request = fragments6(&echo_request(&data), 1232);
        wire.rx.borrow_mut().extend(request);
        let _ = net.poll(now, &mut wire);
        let packets = wire.tx.borrow_mut().drain(..).collect();
        (data, packets)
    };
    lengths.map(&mut answer).collect()
}

/// Each of those requests is answered with all its data.
fn answers_each<const R: usize, const MB: usize>(mtu: usize, lengths: RangeInclusive<usize>) {
    for (data, packets) in replies::<R, MB>(mtu, lengths) {
        let len = data.len() + 48;
        assert!(
            !packets.is_empty(),
            "a request of {len} octets gets no reply"
        );
        assert!(packets.iter().all(|p| p.len() <= mtu), "the link's MTU");
        let reply = payload(&packets);
        assert_eq!(reply[0], 129);
        assert_eq!(&reply[8..], data, "{len} octets");
    }
}

/// A slot of the reassembly arena holds whole blocks of eight octets after
/// the IPv6 header, so it takes a little more than the link's MTU. A host
/// answers those requests too, whatever arenas it was given.
#[test]
fn every_ipv6_echo_a_host_reassembles_is_answered_whole() {
    const R: usize = reassembly_arena(1500);
    const MB: usize = message_arena(1500);
    const JUMBO_R: usize = reassembly_arena(9000);
    const JUMBO_MB: usize = message_arena(9000);
    answers_each::<R, MB>(1500, 1501..=1520);
    answers_each::<JUMBO_R, JUMBO_MB>(9000, 9001..=9024);
    answers_each::<JUMBO_R, MB>(1500, 1501..=1520);
    answers_each::<R, JUMBO_MB>(1500, 1501..=1520);
}

/// A request longer than the slot takes is not answered: no fragment
/// past the slot's end is kept.
#[test]
fn an_ipv6_echo_longer_than_a_host_reassembles_is_not_answered() {
    const R: usize = reassembly_arena(1500);
    const MB: usize = message_arena(1500);
    let answered: Vec<bool> = replies::<R, MB>(1500, 1519..=1522)
        .iter()
        .map(|(_, packets)| !packets.is_empty())
        .collect();
    assert_eq!(answered, [true, true, false, false]);
}

/// Runs `test` on a thread whose stack holds a network with arenas for the
/// longest datagram.
fn with_a_large_stack(test: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(test)
        .unwrap()
        .join()
        .unwrap();
}

/// The longest Echo Request that Total Length can say, 65,535 octets (RFC
/// 791 section 3.1), is answered whole; fragments that complete to one octet
/// more are not.
#[test]
fn the_longest_ipv4_echo_is_answered_whole() {
    const R: usize = reassembly_arena(65_575);
    const MB: usize = message_arena(65_575);
    with_a_large_stack(|| {
        let (data, packets) = reply4::<R, MB>(1500, 65_507, 1480);
        assert!(!packets.is_empty(), "no reply");
        let reply: Vec<u8> = packets.iter().flat_map(|p| p[20..].to_vec()).collect();
        assert_eq!(reply[0], 0);
        assert!(reply[8..] == data);
        let (_, packets) = reply4::<R, MB>(1500, 65_508, 1480);
        assert!(packets.is_empty(), "a reply longer than Total Length");
    });
}

/// The longest Echo Request that Payload Length can say, 65,535 octets after
/// the header (RFC 8200 section 3), is answered whole. The fragment that
/// makes it one octet longer is discarded and draws a Parameter Problem that
/// points at its Fragment Offset (RFC 8200 section 4.5).
#[test]
fn the_longest_ipv6_echo_is_answered_whole() {
    const R: usize = reassembly_arena(65_575);
    const MB: usize = message_arena(65_575);
    with_a_large_stack(|| {
        answers_each::<R, MB>(1500, 65_575..=65_575);
        for (_, packets) in replies::<R, MB>(1500, 65_576..=65_576) {
            assert_eq!(packets.len(), 1);
            assert_eq!(packets[0][40..42], [4, 0], "Parameter Problem, Code 0");
            assert_eq!(packets[0][44..48], [0, 0, 0, 42], "the Fragment Offset");
        }
    });
}
