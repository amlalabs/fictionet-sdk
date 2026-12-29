//! What IP still owes after a poll in which the device refused no frame.
//! The Echo Reply to a host that failed resolution is dropped, and the
//! messages owed behind it are not held up by it: those whose next hop is
//! known go in the same poll. A message that waits for its hop keeps its
//! place. IPv4 (ARP) and IPv6 (Neighbor Discovery).

use std::mem::MaybeUninit;

use fictionet_core::{Address, Cidr};
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv6Address};
use fictionet_net::memory::{
    Borrowed, NoHeap, OwnedLink, OwnedTcp, OwnedUdp, STANDARD_MESSAGES, STANDARD_REASSEMBLY,
    message_arena,
};
use fictionet_net::time::Instant;
use fictionet_net::{BorrowedNet, Limits, Net, OwnedNet};

use super::no_neighbour_place_free::{frames, put};
use super::support::fixed_pipe::FixedPipe;

const OURS: u8 = 1;
const KNOWN: u8 = 2;
/// The host that answers no lookup.
const SILENT: u8 = 3;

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
    let mut net = Net::builder(hardware, super::secrets_of(1, 5), Limits::new())
        .build(port, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[own_address(v6)]).unwrap();
    for ms in (0..5000).step_by(10) {
        net.poll(Instant::from_millis(ms), port);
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
    let (from, to) = (address(v6, host), address(v6, OURS));
    let len = u8::try_from(message.len()).unwrap();
    let mut frame = [mac(OURS), mac(host)].concat();
    if v6 {
        let pseudo = [&from[..], &to, &[0, 0, 0, len, 0, 0, 0, 58], &message].concat();
        message[2..4].copy_from_slice(&sum(&pseudo));
        frame.extend([0x86, 0xdd, 0x60, 0, 0, 0, 0, len, 58, hop_limit]);
        frame.extend([from, to].concat());
    } else {
        let check = sum(&message);
        message[2..4].copy_from_slice(&check);
        let mut header = vec![0x45, 0, 0, 20 + len, 0, host, 0x40, 0, hop_limit, 1, 0, 0];
        header.extend([from, to].concat());
        let check = sum(&header);
        header[10..12].copy_from_slice(&check);
        frame.extend([0x08, 0x00]);
        frame.extend(header);
    }
    frame.extend(message);
    frame
}

fn echo_request(v6: bool, host: u8) -> Vec<u8> {
    let kind = if v6 { 128 } else { 8 };
    let message = [&[kind, 0, 0, 0, 0, host, 0, 1][..], b"echo data."].concat();
    icmp_from(v6, host, 64, message)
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
    ms: i64,
    hosts: &[u8],
) -> Vec<Vec<u8>> {
    for &host in hosts {
        put(wire, &echo_request(v6, host));
    }
    net.poll(Instant::from_millis(ms), port);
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
        net.poll(Instant::from_millis(ms), &mut port);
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
            net.poll(Instant::from_millis(ms), &mut port);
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

/// A network that keeps as many ICMP messages as its `MB` octets hold, on
/// memory of the caller. Host 3 sends an Echo Request in each of `requests`
/// polls, and the frame that tells its link address comes only after them:
/// the replies it gets.
fn replies_after_the_lookup<const MB: usize>(v6: bool, requests: i64) -> usize {
    const LIMITS: Limits = Limits::new();
    let mut memory = vec![MaybeUninit::uninit(); LIMITS.memory_bytes()];
    let (mut port, mut wire) = FixedPipe::pair();
    let hardware = HardwareAddress::Ethernet(EthernetAddress(mac(OURS)));
    let mut net = Net::builder(hardware, super::secrets_of(1, 5), LIMITS)
        .ip_arenas::<STANDARD_REASSEMBLY, MB>()
        .build_in(&mut memory, &mut port, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[own_address(v6)]).unwrap();
    let mut poll = |ms, frame: Option<Vec<u8>>| {
        if let Some(frame) = frame {
            put(&mut wire, &frame);
        }
        net.poll(Instant::from_millis(ms), &mut port);
        let sent = frames(&mut wire);
        sent.iter().filter(|f| replies_to(v6, f, SILENT)).count()
    };
    for ms in (0..5000).step_by(10) {
        poll(ms, None);
    }
    for ms in 5000..5000 + requests {
        let answered = poll(ms, Some(echo_request(v6, SILENT)));
        assert_eq!(answered, 0, "control: the replies wait");
    }
    poll(5100, Some(lookup_from(v6, SILENT)))
}

/// Each of five Echo Requests is answered once the link address is known
/// (RFC 1122 section 3.2.2.6: "Every host MUST implement an ICMP Echo server
/// function that receives Echo Requests and sends corresponding Echo
/// Replies").
#[test]
fn requests_before_the_arp_reply_are_answered() {
    let answered = replies_after_the_lookup::<STANDARD_MESSAGES>(false, 5);
    assert_eq!(answered, 5);
}

/// The same over IPv6 (RFC 4443 section 4.2).
#[test]
fn requests_before_the_neighbor_advertisement_are_answered() {
    let answered = replies_after_the_lookup::<STANDARD_MESSAGES>(true, 5);
    assert_eq!(answered, 5);
}

/// A network keeps as many messages as the program asked for, 16 when it
/// did not ask, and the requests after those get no reply.
#[test]
fn a_network_keeps_as_many_messages_as_asked_for() {
    for v6 in [false, true] {
        let four = replies_after_the_lookup::<{ message_arena(1500, 4) }>(v6, 20);
        let seven = replies_after_the_lookup::<{ message_arena(1500, 7) }>(v6, 20);
        let default = replies_after_the_lookup::<STANDARD_MESSAGES>(v6, 20);
        assert_eq!((four, seven, default), (4, 7, 16), "v6 {v6}");
    }
}

/// Each message less takes its 1520 octets off the network.
#[test]
fn a_network_for_fewer_messages_is_smaller() {
    type Keeps<const MB: usize> = Net<
        OwnedTcp<Borrowed<'static>>,
        OwnedUdp<false, Borrowed<'static>, NoHeap>,
        OwnedLink<Borrowed<'static>>,
        STANDARD_REASSEMBLY,
        MB,
    >;
    let less = size_of::<BorrowedNet<'static>>() - size_of::<Keeps<{ message_arena(1500, 4) }>>();
    assert_eq!(less, 12 * 1520);
}
