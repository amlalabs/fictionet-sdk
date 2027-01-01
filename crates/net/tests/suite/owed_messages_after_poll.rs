//! What IP still owes after a poll in which the device refused no frame.
//! The Echo Reply to a host that failed resolution is dropped, and the
//! messages owed behind it are not held up by it: those whose next hop is
//! known go in the same poll. A message that waits for its hop keeps its
//! place. IPv4 (ARP) and IPv6 (Neighbor Discovery).

use std::mem::MaybeUninit;
use std::rc::Rc;
use std::time::Duration;

use fictionet_core::{Address, Cidr, Time};
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv6Address};
use fictionet_net::error::LayoutError;
use fictionet_net::memory::{IpMemory, LinkMemory, TcpMemory, UdpMemory};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::{Limits, Net, OwnedNet};

use super::allocator::Ledger;
use super::no_neighbour_place_free::{frames, put};
use super::own_address::{udp_packet_v4, udp_packet_v6};
use super::support::fixed_pipe::FixedPipe;

const OURS: u8 = 1;
const KNOWN: u8 = 2;
/// The host that answers no lookup.
const SILENT: u8 = 3;

/// How many messages a network keeps when the program does not say.
const DEFAULT_MESSAGES: u8 = if cfg!(feature = "small") { 4 } else { 16 };

const fn mac(host: u8) -> [u8; 6] {
    [2, 0, 0, 0, 0, host]
}

/// The octets of the address of `host`.
fn address(v6: bool, host: u8) -> Vec<u8> {
    if v6 {
        let mut octets = vec![0; 16];
        octets[0] = 0xfd;
        octets[15] = host;
        octets
    } else {
        vec![10, 0, 0, host]
    }
}

/// The address of host 1 and its network.
fn own_address(v6: bool) -> Cidr {
    if v6 {
        let ours = Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 1);
        Cidr::new(Address::from(ours), 64).unwrap()
    } else {
        Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap()
    }
}

/// The network of host 1 on `port`, its address usable, at 5 s.
fn network(v6: bool, port: &mut FixedPipe, wire: &mut FixedPipe) -> OwnedNet {
    let hardware = HardwareAddress::Ethernet(EthernetAddress(mac(OURS)));
    let mut net = Net::builder(hardware, super::secrets_of(1, 5))
        .build(port, Time::ZERO)
        .unwrap();
    net.set_ip_addrs(&[own_address(v6)]).unwrap();
    for ms in (0..5000).step_by(10) {
        net.poll(Time::from_millis(ms), port);
        frames(wire);
    }
    net
}

/// The Internet checksum of `octets`.
fn sum(octets: &[u8]) -> [u8; 2] {
    let mut total = 0u32;
    for pair in octets.chunks(2) {
        let low = pair.get(1).copied().unwrap_or(0);
        total += u32::from(u16::from_be_bytes([pair[0], low]));
    }
    while total > 0xffff {
        total = (total & 0xffff) + (total >> 16);
    }
    (!u16::try_from(total).unwrap()).to_be_bytes()
}

/// The frame with which `host` sends the ICMP message `message`, its
/// checksum zero, to host 1.
fn icmp_from(v6: bool, host: u8, hop_limit: u8, mut message: Vec<u8>) -> Vec<u8> {
    if v6 {
        let [high, low] = u16::try_from(message.len()).unwrap().to_be_bytes();
        let ends = [address(v6, host), address(v6, OURS)].concat();
        let pseudo = [&ends[..], &[0, 0, high, low, 0, 0, 0, 58], &message].concat();
        message[2..4].copy_from_slice(&sum(&pseudo));
    } else {
        let check = sum(&message);
        message[2..4].copy_from_slice(&check);
    }
    let protocol = if v6 { 58 } else { 1 };
    packet_from(v6, host, (protocol, hop_limit), &message)
}

/// The frame with which `host` sends `data` to host 1, its protocol and its
/// hop limit `(protocol, hop_limit)`.
fn packet_from(v6: bool, host: u8, (protocol, hop_limit): (u8, u8), data: &[u8]) -> Vec<u8> {
    let ends = [address(v6, host), address(v6, OURS)].concat();
    let len = u16::try_from(data.len()).unwrap();
    let mut frame = [mac(OURS), mac(host)].concat();
    if v6 {
        let [high, low] = len.to_be_bytes();
        frame.extend([0x86, 0xdd, 0x60, 0, 0, 0, high, low, protocol, hop_limit]);
        frame.extend(ends);
    } else {
        let [high, low] = (20 + len).to_be_bytes();
        let mut header = vec![
            0x45, 0, high, low, 0, host, 0x40, 0, hop_limit, protocol, 0, 0,
        ];
        header.extend(ends);
        let check = sum(&header);
        header[10..12].copy_from_slice(&check);
        frame.extend([0x08, 0x00]);
        frame.extend(header);
    }
    frame.extend(data);
    frame
}

fn echo_request(v6: bool, host: u8) -> Vec<u8> {
    echo_request_of(v6, host, 10)
}

/// An Echo Request of `host` with `data` octets of data.
fn echo_request_of(v6: bool, host: u8, data: usize) -> Vec<u8> {
    let mut message = vec![if v6 { 128 } else { 8 }, 0, 0, 0, 0, host, 0, 1];
    message.resize(8 + data, 0x5a);
    icmp_from(v6, host, 64, message)
}

/// The data octets of an Echo Request that fills a packet of 1500 octets.
const fn full(v6: bool) -> usize {
    if v6 { 1500 - 48 } else { 1500 - 28 }
}

/// A UDP datagram of `host` that fills a packet of 1500 octets, to a port
/// that no socket has.
fn datagram(v6: bool, host: u8) -> Vec<u8> {
    let len = u16::try_from(full(v6) + 8).unwrap().to_be_bytes();
    let mut data = vec![0, 9, 0, 53, len[0], len[1], 0, 0];
    data.resize(8 + full(v6), 0x5a);
    let ends = [address(v6, host), address(v6, OURS)].concat();
    let pseudo = [&ends[..], &[0, 0, len[0], len[1], 0, 0, 0, 17], &data].concat();
    data[6..8].copy_from_slice(&sum(&pseudo));
    packet_from(v6, host, (17, 64), &data)
}

/// The first fragment of the datagram `id` of `host`, of the most data that a
/// packet of 1500 octets has room for. No other comes.
fn first_fragment(v6: bool, host: u8, id: u8) -> Vec<u8> {
    if v6 {
        let mut data = vec![17, 0, 0, 1, 0, 0, 0, id];
        data.resize(8 + 1448, 0x5a);
        return packet_from(v6, host, (44, 64), &data);
    }
    let mut frame = packet_from(v6, host, (17, 64), &[0x5a; 1480]);
    frame[14 + 5] = id;
    frame[14 + 6] = 0x20;
    frame[14 + 10..14 + 12].fill(0);
    let check = sum(&frame[14..34]);
    frame[14 + 10..14 + 12].copy_from_slice(&check);
    frame
}

/// Whether `frame` is the Time Exceeded of a reassembly, to `host`.
fn time_exceeded_to(v6: bool, frame: &[u8], host: u8) -> bool {
    let message = if v6 { &frame[54..56] } else { &frame[34..36] };
    frame[..6] == mac(host) && message == [if v6 { 3 } else { 11 }, 1]
}

/// Whether `frame` is a Destination Unreachable to `host` with all that one
/// may quote of a long datagram: 576 octets in all (RFC 1812 section
/// 4.3.2.3), 1280 with IPv6 (RFC 4443 section 2.4 (c)).
fn full_unreachable_to(v6: bool, frame: &[u8], host: u8) -> bool {
    let to_host = frame[..6] == mac(host);
    if v6 {
        to_host && frame[20] == 58 && frame[54] == 1 && frame.len() == 14 + 1280
    } else {
        to_host && frame[12..14] == [8, 0] && frame[34] == 3 && frame.len() == 14 + 576
    }
}

/// The frame with which `host` asks for the link address of host 1, and
/// tells its own.
fn lookup_from(v6: bool, host: u8) -> Vec<u8> {
    if v6 {
        let mut message = vec![135, 0, 0, 0, 0, 0, 0, 0];
        message.extend(address(v6, OURS));
        message.extend([1, 1]);
        message.extend(mac(host));
        return icmp_from(v6, host, 255, message);
    }
    let mut frame = [[0xff; 6], mac(host)].concat();
    frame.extend([0x08, 0x06, 0, 1, 0x08, 0, 6, 4, 0, 1]);
    frame.extend(mac(host));
    frame.extend(address(v6, host));
    frame.extend([0; 6]);
    frame.extend(address(v6, OURS));
    frame
}

/// Whether `frame` asks for the link address of `host`.
fn asks_for(v6: bool, frame: &[u8], host: u8) -> bool {
    if v6 {
        frame[12..14] == [0x86, 0xdd]
            && frame[20] == 58
            && frame[54] == 135
            && frame[62..78] == address(v6, host)
    } else {
        frame[12..14] == [0x08, 0x06] && frame[21] == 1 && frame[38..42] == address(v6, host)
    }
}

/// Whether `frame` is an Echo Reply to `host`.
fn replies_to(v6: bool, frame: &[u8], host: u8) -> bool {
    let to_host = frame[..6] == mac(host);
    if v6 {
        to_host && frame[12..14] == [0x86, 0xdd] && frame[20] == 58 && frame[54] == 129
    } else {
        to_host && frame[12..14] == [0x08, 0x00] && frame[23] == 1 && frame[34] == 0
    }
}

/// One poll at `ms` that reads an Echo Request from each of `hosts`, in
/// order: the frames it sent.
fn poll_reading(
    v6: bool,
    net: &mut OwnedNet,
    (port, wire): (&mut FixedPipe, &mut FixedPipe),
    ms: u64,
    hosts: &[u8],
) -> Vec<Vec<u8>> {
    for &host in hosts {
        put(wire, &echo_request(v6, host));
    }
    net.poll(Time::from_millis(ms), port);
    frames(wire)
}

/// The host 3 fails resolution; then one poll reads `refused` Echo Requests
/// from it and then one from host 2, which is known. Over IPv4 the host that
/// failed is not looked up again yet, and its replies are refused. Over IPv6
/// its next lookup starts at once (RFC 4861 section 7.3.3), and its replies
/// are dropped when that one fails.
fn known_host_is_answered_behind(v6: bool, refused: usize) {
    let (mut port, mut wire) = FixedPipe::pair();
    let mut net = network(v6, &mut port, &mut wire);
    put(&mut wire, &lookup_from(v6, KNOWN));
    let sent = poll_reading(v6, &mut net, (&mut port, &mut wire), 5000, &[KNOWN]);
    let answered = sent.iter().any(|f| replies_to(v6, f, KNOWN));
    assert!(answered, "control: host 2 is known");

    let sent = poll_reading(v6, &mut net, (&mut port, &mut wire), 5000, &[SILENT]);
    let mut asked = sent.iter().filter(|f| asks_for(v6, f, SILENT)).count();
    let (mut ms, mut last) = (5000, 5000);
    while ms < last + 1500 {
        ms += 10;
        net.poll(Time::from_millis(ms), &mut port);
        for frame in frames(&mut wire) {
            if asks_for(v6, &frame, SILENT) {
                (asked, last) = (asked + 1, ms);
            }
        }
    }
    assert_eq!(asked, 3, "control: host 3 was asked for three times");

    let mut hosts = vec![SILENT; refused];
    hosts.push(KNOWN);
    let mut sent = poll_reading(v6, &mut net, (&mut port, &mut wire), ms, &hosts);
    let asks = sent.iter().any(|f| asks_for(v6, f, SILENT));
    assert_eq!(asks, v6, "control: a new lookup of host 3");
    if v6 {
        // The lookup fails a second after the last of its three solicitations.
        for _ in 0..300 {
            ms += 10;
            net.poll(Time::from_millis(ms), &mut port);
            sent.extend(frames(&mut wire));
        }
        let asked = sent.iter().filter(|f| asks_for(v6, f, SILENT)).count();
        assert_eq!(asked, 3, "control: the lookup failed");
    }
    let answered = sent.iter().filter(|f| replies_to(v6, f, KNOWN)).count();
    assert_eq!(answered, 1, "answers to host 2 behind {refused} refused");

    put(&mut wire, &lookup_from(v6, SILENT));
    let sent = poll_reading(v6, &mut net, (&mut port, &mut wire), ms, &[]);
    let owed = sent.iter().any(|f| replies_to(v6, f, SILENT));
    assert!(!owed, "control: the replies to host 3 are gone");
}

#[test]
fn a_known_host_is_answered_behind_a_failed_arp_lookup() {
    known_host_is_answered_behind(false, 1);
}

#[test]
fn a_known_host_is_answered_behind_a_failed_neighbor_discovery() {
    known_host_is_answered_behind(true, 1);
}

/// Three refused replies and the one to host 2 fill the ring of messages
/// IP owes.
#[test]
fn a_known_host_is_answered_behind_several_refused_replies() {
    known_host_is_answered_behind(false, 3);
    known_host_is_answered_behind(true, 3);
}

/// One poll in which the lookup of host 3 fails over IPv6 reads `refused`
/// Echo Requests from it and then one from host 2, which is known. The link
/// refuses the replies to host 3, and host 2 is answered in that poll.
fn known_host_is_answered_in_the_poll_a_lookup_fails(refused: usize) {
    let (mut port, mut wire) = FixedPipe::pair();
    let mut net = network(true, &mut port, &mut wire);
    put(&mut wire, &lookup_from(true, KNOWN));
    poll_reading(true, &mut net, (&mut port, &mut wire), 5000, &[KNOWN]);
    let mut asked = 0;
    for (ms, hosts) in [(5000, &[SILENT][..]), (6000, &[]), (7000, &[])] {
        let sent = poll_reading(true, &mut net, (&mut port, &mut wire), ms, hosts);
        asked += sent.iter().filter(|f| asks_for(true, f, SILENT)).count();
    }
    assert_eq!(asked, 3, "control: host 3 was asked for three times");

    let mut hosts = vec![SILENT; refused];
    hosts.push(KNOWN);
    let sent = poll_reading(true, &mut net, (&mut port, &mut wire), 8000, &hosts);
    let answered = sent.iter().filter(|f| replies_to(true, f, KNOWN)).count();
    assert_eq!(answered, 1, "answers to host 2 behind {refused} refused");
    let asks = sent.iter().any(|f| asks_for(true, f, SILENT));
    assert!(!asks, "control: no lookup in the poll in which one failed");

    put(&mut wire, &lookup_from(true, SILENT));
    let sent = poll_reading(true, &mut net, (&mut port, &mut wire), 8001, &[]);
    let owed = sent.iter().any(|f| replies_to(true, f, SILENT));
    assert!(!owed, "control: the replies to host 3 were refused");
}

#[test]
fn a_known_host_is_answered_in_the_poll_a_neighbor_discovery_fails() {
    for refused in [1, 3] {
        known_host_is_answered_in_the_poll_a_lookup_fails(refused);
    }
}

/// The first message owed waits for its hop, and the poll ends. Once the
/// hop answers, both messages go in one poll.
#[test]
fn a_message_that_waits_for_its_hop_ends_the_poll() {
    for v6 in [false, true] {
        let (mut port, mut wire) = FixedPipe::pair();
        let mut net = network(v6, &mut port, &mut wire);
        put(&mut wire, &lookup_from(v6, KNOWN));
        let hosts = [SILENT, KNOWN];
        let sent = poll_reading(v6, &mut net, (&mut port, &mut wire), 5000, &hosts);
        let asks = sent.iter().any(|f| asks_for(v6, f, SILENT));
        assert!(asks, "v6 {v6}: the first reply waits for its hop");

        put(&mut wire, &lookup_from(v6, SILENT));
        let sent = poll_reading(v6, &mut net, (&mut port, &mut wire), 5010, &[]);
        for host in hosts {
            let answered = sent.iter().any(|f| replies_to(v6, f, host));
            assert!(answered, "v6 {v6}: host {host} has no answer");
        }
    }
}

/// Host 3 sends an Echo Request in each of `requests` polls, and the frame
/// that tells its link address comes only after them: the replies it gets
/// from a network that keeps `messages` messages.
fn replies_after_the_lookup(messages: usize, v6: bool, requests: usize) -> usize {
    let sent = sent_after_the_lookup(messages, v6, vec![echo_request(v6, SILENT); requests]);
    sent.iter().filter(|f| replies_to(v6, f, SILENT)).count()
}

/// Host 3 sends each of `packets` in a poll of its own, and the frame that
/// tells its link address comes only after them: what it then gets from a
/// network that keeps `messages` messages.
fn sent_after_the_lookup(messages: usize, v6: bool, packets: Vec<Vec<u8>>) -> Vec<Vec<u8>> {
    sent_in_both(messages, v6, &in_turn(packets))
}

/// Each of `packets` with the millisecond of its poll, from 5 s on.
fn in_turn(packets: Vec<Vec<u8>>) -> Vec<(u64, Vec<u8>)> {
    (5000..).zip(packets).collect()
}

/// What [`lookup`] says of a network on memory of the caller and of one on a
/// heap, which is the same.
fn sent_in_both(messages: usize, v6: bool, packets: &[(u64, Vec<u8>)]) -> Vec<Vec<u8>> {
    let limits = Limits::new().icmp_messages(messages);
    let mut memory = vec![MaybeUninit::uninit(); limits.memory_bytes()];
    let (mut port, wire) = FixedPipe::pair();
    let net = Net::builder_in(ethernet(), super::secrets_of(1, 5), limits)
        .build_in(&mut memory, &mut port, Time::ZERO)
        .unwrap();
    let sent = lookup(net, (port, wire), v6, packets);
    let ledger = Rc::new(Ledger::new(usize::MAX));
    let (net, pipe) = on_heap(&ledger, messages);
    assert_eq!(lookup(net, pipe, v6, packets), sent, "on a heap");
    sent
}

const fn ethernet() -> HardwareAddress {
    HardwareAddress::Ethernet(EthernetAddress(mac(OURS)))
}

/// A network that keeps `messages` messages on the heap of `ledger`.
fn on_heap(ledger: &Rc<Ledger>, messages: usize) -> (OwnedNet<Rc<Ledger>>, (FixedPipe, FixedPipe)) {
    let (mut port, wire) = FixedPipe::pair();
    let net = Net::builder(ethernet(), super::secrets_of(1, 5))
        .allocator(Rc::clone(ledger))
        .icmp_messages(messages)
        .build(&mut port, Time::ZERO)
        .unwrap();
    (net, (port, wire))
}

/// Host 3 sends each of `packets` in a poll at its millisecond, and then the frame
/// that tells its link address: what it then gets from `net`, whose IPv4
/// reassemblies end after 3 ms.
fn lookup<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut net: Net<TM, UM, LM, IM>,
    (mut port, mut wire): (FixedPipe, FixedPipe),
    v6: bool,
    packets: &[(u64, Vec<u8>)],
) -> Vec<Vec<u8>> {
    net.set_ip_addrs(&[own_address(v6)]).unwrap();
    net.set_reassembly_timeout(Duration::from_millis(3))
        .unwrap();
    let mut poll = |ms, frame: Option<&[u8]>| {
        if let Some(frame) = frame {
            put(&mut wire, frame);
        }
        net.poll(Time::from_millis(ms), &mut port);
        let mut sent = frames(&mut wire);
        // Not the answer to its own lookup.
        sent.retain(|f| f[..6] == mac(SILENT) && f[12..14] != [8, 6] && f.get(54) != Some(&136));
        sent
    };
    for ms in (0..5000).step_by(10) {
        poll(ms, None);
    }
    let mut last = 5000;
    for (ms, packet) in packets {
        let sent = poll(*ms, Some(packet));
        assert!(sent.is_empty(), "control: what is owed waits");
        last = *ms;
    }
    poll(last + 70, Some(&lookup_from(v6, SILENT)))
}

/// Each of five Echo Requests is answered once the link address is known
/// (RFC 1122 section 3.2.2.6: "Every host MUST implement an ICMP Echo server
/// function that receives Echo Requests and sends corresponding Echo
/// Replies").
#[test]
fn requests_before_the_arp_reply_are_answered() {
    let answered = replies_after_the_lookup(16, false, 5);
    assert_eq!(answered, 5);
}

/// The same over IPv6 (RFC 4443 section 4.2).
#[test]
fn requests_before_the_neighbor_advertisement_are_answered() {
    let answered = replies_after_the_lookup(16, true, 5);
    assert_eq!(answered, 5);
}

/// A network keeps as many messages as the program asked for, and the requests
/// after those get no reply. It asks for 16 when it does not say, and with the
/// feature `small` for 4.
#[test]
fn a_network_keeps_as_many_messages_as_asked_for() {
    let octets = Limits::new().memory_bytes();
    let asked = Limits::new().icmp_messages(DEFAULT_MESSAGES.into());
    assert_eq!(octets, asked.memory_bytes());
    for v6 in [false, true] {
        for count in [4, 7, 16, 17, 25] {
            assert_eq!(replies_after_the_lookup(count, v6, 28), count, "v6 {v6}");
        }
    }
}

/// While the answers to host 3 take all the places of a network on the heap, one more
/// is dropped, and the datagrams that host 2 sends and gets go on.
#[test]
fn datagrams_go_on_while_every_message_waits() {
    for v6 in [false, true] {
        let (mut port, mut wire) = FixedPipe::pair();
        let mut net = network(v6, &mut port, &mut wire);
        let socket = net
            .bind_udp(7, UdpBuffers::new(), UdpOptions::new())
            .unwrap();
        put(&mut wire, &lookup_from(v6, KNOWN));
        let hosts = [SILENT; DEFAULT_MESSAGES as usize + 1];
        poll_reading(v6, &mut net, (&mut port, &mut wire), 5000, &hosts);

        let packet = if v6 {
            let of = |host| address(v6, host).try_into().unwrap();
            [&[0x86, 0xdd][..], &udp_packet_v6(of(KNOWN), of(OURS), 9, 7)].concat()
        } else {
            let of = |host| address(v6, host).try_into().unwrap();
            [&[0x08, 0x00][..], &udp_packet_v4(of(KNOWN), of(OURS), 9, 7)].concat()
        };
        put(&mut wire, &[&mac(OURS)[..], &mac(KNOWN), &packet].concat());
        poll_reading(v6, &mut net, (&mut port, &mut wire), 5010, &[]);
        let mut read = [0; 64];
        let (len, from) = net.udp_mut(&socket).recv_from(&mut read).unwrap();
        net.udp_mut(&socket).send_to(&read[..len], from).unwrap();
        let sent = poll_reading(v6, &mut net, (&mut port, &mut wire), 5020, &[]);
        let to_known = sent.iter().filter(|f| f[..6] == mac(KNOWN)).count();
        assert_eq!(to_known, 1, "v6 {v6}: the datagram to host 2");

        put(&mut wire, &lookup_from(v6, SILENT));
        let sent = poll_reading(v6, &mut net, (&mut port, &mut wire), 5030, &[]);
        let answered = sent.iter().filter(|f| replies_to(v6, f, SILENT)).count();
        assert_eq!(answered, usize::from(DEFAULT_MESSAGES), "v6 {v6}");
    }
}

/// Fewer than four places have no layout.
#[test]
fn a_network_keeps_at_least_four_messages() {
    let octets = |count| Limits::new().icmp_messages(count).try_memory_bytes();
    assert_eq!(octets(3), Err(LayoutError::InvalidConfig));
    assert!(octets(4).unwrap() < octets(16).unwrap());
}

/// On a heap a message that does not wait takes its entry alone.
#[test]
fn a_network_on_a_heap_takes_no_octets_for_messages_that_do_not_wait() {
    let octets = |messages| {
        let ledger = Rc::new(Ledger::new(usize::MAX));
        let _net = on_heap(&ledger, messages);
        ledger.octets()
    };
    let further = octets(16) - octets(4);
    assert!(further <= 12 * 64, "{further} octets for 12 more messages");
}

/// On memory of the caller each Time Exceeded has the octets of the longest one,
/// not of the longest reply.
#[test]
fn a_time_exceeded_takes_no_more_memory_than_the_longest() {
    let limits = Limits::new().icmp_messages(16);
    let bytes = |packet| limits.packet_bytes(packet).memory_bytes();
    let whole = bytes(9_000 + 8) - bytes(9_000);
    // Four datagrams in reassembly and a packet inside the host, each octet of eight
    // with one that says which came; and 16 replies.
    assert_eq!(whole, 5 * 9 + 16 * 8);
}

/// Sixteen requests of any size that fits a packet are answered.
#[test]
fn sixteen_requests_of_any_size_are_answered() {
    for v6 in [false, true] {
        for data in [10, 56, 200, 500, 1000, full(v6)] {
            let packets = vec![echo_request_of(v6, SILENT, data); 30];
            let sent = sent_after_the_lookup(16, v6, packets);
            assert_eq!(sent.len(), 16, "v6 {v6}, {data} octets");
        }
    }
}

/// An allocator that gives no more costs the messages that have no room, and
/// nothing else: the others go, and once it gives again, all sixteen do.
#[test]
fn a_refused_request_costs_only_the_messages_without_room() {
    for v6 in [false, true] {
        let ledger = Rc::new(Ledger::new(usize::MAX));
        let (net, pipe) = on_heap(&ledger, 16);
        ledger.grant(0);
        let mut packets = vec![echo_request_of(v6, SILENT, 56); 3];
        packets.extend(vec![echo_request_of(v6, SILENT, full(v6)); 2]);
        packets.push(echo_request_of(v6, SILENT, 56));
        let sent = lookup(net, pipe, v6, &in_turn(packets));
        assert_eq!(sent.len(), 5, "v6 {v6}: all but the second whole packet");

        // One refusal costs one message.
        let ledger = Rc::new(Ledger::new(usize::MAX));
        let (net, pipe) = on_heap(&ledger, 16);
        ledger.refuse_one_after(0);
        let packets = vec![echo_request_of(v6, SILENT, full(v6)); 9];
        let sent = lookup(net, pipe, v6, &in_turn(packets));
        assert_eq!(sent.len(), 8, "v6 {v6}");
    }
}

/// Four errors with full quotations have room at first.
#[test]
fn four_errors_with_full_quotations_need_no_more_memory() {
    let ledger = Rc::new(Ledger::new(usize::MAX));
    let (net, pipe) = on_heap(&ledger, 4);
    ledger.grant(0);
    let sent = lookup(net, pipe, false, &in_turn(vec![datagram(false, SILENT); 4]));
    assert_eq!(sent.len(), 4);
    assert!(sent.iter().all(|f| full_unreachable_to(false, f, SILENT)));
}

/// `count` Echo Requests with `data` octets, and four datagrams of which only the
/// first fragment comes, which end after them: an IPv6 one 60 s after it began
/// (RFC 8200 section 4.5). The last frame is for others.
fn requests_and_four_that_end(v6: bool, count: usize, data: usize) -> Vec<(u64, Vec<u8>)> {
    let requests = (64_900..).zip(vec![echo_request_of(v6, SILENT, data); count]);
    let began = if v6 { 5000 } else { 64_990 };
    let parts = (began..).zip((0..4).map(|id| first_fragment(v6, SILENT, id)));
    let mut packets: Vec<_> = requests.chain(parts).collect();
    packets.push((65_010, vec![0; 60]));
    packets.sort_by_key(|&(ms, _)| ms);
    packets
}

/// The Time Exceeded of each reassembly waits behind sixteen replies of any size
/// (RFC 1122 section 3.3.2, RFC 8200 section 4.5).
#[test]
fn every_reassembly_that_ends_behind_sixteen_replies_is_told_of() {
    for v6 in [false, true] {
        for data in [56, full(v6)] {
            let sent = sent_in_both(16, v6, &requests_and_four_that_end(v6, 16, data));
            assert_eq!(sent.len(), 20, "v6 {v6}, {data} octets");
            assert!(sent[16..].iter().all(|f| time_exceeded_to(v6, f, SILENT)));
        }
    }
}

/// Replies leave the octets of four Time Exceeded messages free: without a grant
/// all but the first are lost, and the errors are not.
#[test]
fn replies_leave_room_for_four_that_end() {
    for v6 in [false, true] {
        let ledger = Rc::new(Ledger::new(usize::MAX));
        let (net, pipe) = on_heap(&ledger, 16);
        ledger.grant(0);
        let packets = requests_and_four_that_end(v6, 16, full(v6));
        let sent = lookup(net, pipe, v6, &packets);
        assert_eq!(sent.len(), 5, "v6 {v6}");
        assert!(sent[1..].iter().all(|f| time_exceeded_to(v6, f, SILENT)));
    }
}

/// Twelve Time Exceeded messages of 576 octets have room at first. The next asks
/// for more, and one refusal costs one message.
#[test]
fn a_refused_request_costs_only_the_time_exceeded_that_asked() {
    let packets: Vec<_> = (0..14)
        .map(|id| first_fragment(false, SILENT, id))
        .collect();
    let others = vec![vec![0; 60]; 4];
    let packets = in_turn([packets, others].concat());
    assert_eq!(sent_in_both(16, false, &packets).len(), 14);

    let ledger = Rc::new(Ledger::new(usize::MAX));
    let (net, pipe) = on_heap(&ledger, 16);
    ledger.grant(0);
    assert_eq!(lookup(net, pipe, false, &packets).len(), 12);

    let ledger = Rc::new(Ledger::new(usize::MAX));
    let (net, pipe) = on_heap(&ledger, 16);
    ledger.refuse_one_after(0);
    assert_eq!(lookup(net, pipe, false, &packets).len(), 13);
}

/// Sixteen requests with the 56 octets of data that `ping` sends, and an
/// error with a full quotation behind them, wait for the link address.
#[test]
fn an_error_with_a_full_quotation_waits_behind_fifteen_pings() {
    for v6 in [false, true] {
        let mut packets = vec![echo_request_of(v6, SILENT, 56); 15];
        packets.push(datagram(v6, SILENT));
        let sent = sent_after_the_lookup(16, v6, packets);
        assert_eq!(sent.len(), 16, "v6 {v6}");
        assert!(full_unreachable_to(v6, &sent[15], SILENT), "v6 {v6}");
    }
}

/// As many errors as go at once ([`BURST`](fictionet_layer_ip::BURST)) wait,
/// each with a full quotation.
#[test]
fn ten_errors_with_full_quotations_wait() {
    for v6 in [false, true] {
        let sent = sent_after_the_lookup(16, v6, vec![datagram(v6, SILENT); 10]);
        assert_eq!(sent.len(), 10, "v6 {v6}");
        assert!(sent.iter().all(|f| full_unreachable_to(v6, f, SILENT)));
    }
}
