//! A poll of one frame tells the sockets what `poll` tells them, also when
//! the device has no frame: that the layers below may send again what they
//! put off, and that a neighbour did not answer. A caller may split its
//! polls without losing either.

use fictionet_core::{Address, Cidr, Endpoint, Time};
use fictionet_interface_datagrams::{IcmpMessage, SendRefusal};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpError, UdpOptions};
use fictionet_net::{Net, OwnedNet, PollResult};

use super::no_neighbour_place_free::{frames, put};
use super::pair::{ipv4, ones};
use super::support::fixed_pipe::FixedPipe;
use super::v6::eth_icmpv6;

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(2048).send_bytes(2048);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(8).bytes(2048);

const ME: [u8; 6] = [2, 0, 0, 0, 0, 1];
const ME6: u128 = 0xfd00 << 112 | 1;
const SILENT6: u128 = 0xfd00 << 112 | 3;
const ROUTER6: u128 = 0xfe80 << 112 | 2;
const BEHIND_ROUTER6: u128 = 0x2001_0db8 << 96 | 5;

const fn at(ms: u64) -> Time {
    Time::from_millis(ms)
}

const fn v6(bits: u128) -> Address {
    Address::v6(bits)
}

/// A host at `10.0.0.1` and `fd00::1` whose addresses are tested, at 4990 ms.
fn host(port: &mut FixedPipe, wire: &mut FixedPipe) -> OwnedNet {
    let hardware = HardwareAddress::Ethernet(EthernetAddress(ME));
    let mut net = Net::builder(hardware, super::secrets_of(1, 1))
        .neighbors(8)
        .tcp_capacity(12)
        .udp_capacity(1)
        .build(port, Time::ZERO)
        .unwrap();
    net.set_ip_addrs(&[
        Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap(),
        Cidr::new(v6(ME6), 64).unwrap(),
    ])
    .unwrap();
    for ms in (0..5000).step_by(10) {
        net.poll(at(ms), port);
        frames(wire);
    }
    net
}

/// The errors a socket read, each with the time.
type Told = Vec<(u64, String)>;

/// How a caller drives the network at one moment.
#[derive(Clone, Copy, Debug)]
enum Drive {
    Poll,
    NoFrameThenPoll,
    NoFrameThenEgress,
}

/// The errors a socket reads and the frames the host sends, each with the
/// time, in the 25 s after the socket sent to `silent`, which never answers.
fn told_and_sent(silent: Address, tcp: bool, drive: Drive) -> (Told, Vec<(u64, Vec<u8>)>) {
    let (mut port, mut wire) = FixedPipe::pair();
    let mut net = host(&mut port, &mut wire);
    let remote = Endpoint::new(silent, 9000);
    let udp = net.bind_udp(9000, UDP, UdpOptions::new()).unwrap();
    let stream = tcp.then(|| {
        net.connect(remote, LocalPort::Any, TCP, TcpOptions::new())
            .unwrap()
    });
    if !tcp {
        net.udp_mut(&udp).send_to(b"anyone", remote).unwrap();
    }
    let mut errors = Vec::new();
    let mut sent = Vec::new();
    for ms in (5000..30_000).step_by(100) {
        let answer = match drive {
            Drive::Poll => net.poll(at(ms), &mut port),
            Drive::NoFrameThenPoll => {
                let _ = net.poll_ingress_single(at(ms), &mut super::NoFrames);
                net.poll(at(ms), &mut port)
            }
            Drive::NoFrameThenEgress => {
                let _ = net.poll_ingress_single(at(ms), &mut super::NoFrames);
                net.poll_egress(at(ms), &mut port)
            }
        };
        sent.extend(frames(&mut wire).into_iter().map(|frame| (ms, frame)));
        let error = match &stream {
            Some(stream) => net
                .tcp_mut(stream)
                .take_error()
                .unwrap()
                .map(|e| format!("{e:?}")),
            None => net
                .udp_mut(&udp)
                .take_error()
                .unwrap()
                .map(|e| format!("{e:?}")),
        };
        assert!(
            error.is_none() || answer == PollResult::SocketStateChanged,
            "the poll that hands an error up says that a socket changed"
        );
        errors.extend(error.map(|e| (ms, e)));
    }
    (errors, sent)
}

/// What the socket is told when `poll` drives the host; split polls tell
/// it the same and send the same frames at the same times.
fn split_polls_tell_and_send_the_same(silent: Address, tcp: bool) -> Told {
    let whole = told_and_sent(silent, tcp, Drive::Poll);
    assert_ne!(whole.1, [], "frames go to the silent neighbour");
    for drive in [Drive::NoFrameThenPoll, Drive::NoFrameThenEgress] {
        assert_eq!(told_and_sent(silent, tcp, drive), whole, "{drive:?}");
    }
    whole.0
}

/// The datagram that waited is answered once, with Address Unreachable,
/// when the third solicitation went unanswered (RFC 4861 section 7.2.2).
#[test]
fn a_udp_socket_hears_of_a_silent_ipv6_neighbour() {
    let unreachable = UdpError::Icmp(IcmpMessage::ADDRESS_UNREACHABLE6);
    assert_eq!(
        split_polls_tell_and_send_the_same(v6(SILENT6), false),
        [(8000, format!("{unreachable:?}"))]
    );
}

/// The SYN that waited is answered so, and each SYN sent again after it.
#[test]
fn a_tcp_connection_hears_of_a_silent_ipv6_neighbour() {
    let unreachable = format!("{:?}", IcmpMessage::ADDRESS_UNREACHABLE6);
    assert_eq!(
        split_polls_tell_and_send_the_same(v6(SILENT6), true),
        [8000, 15000, 26000].map(|ms| (ms, unreachable.clone()))
    );
}

/// A silent IPv4 neighbour: the datagram that waited is refused as a local
/// network error (RFC 791 section 3.3) when the third request went
/// unanswered. A TCP connection is told nothing: RFC 1122 has no report
/// for it.
#[test]
fn split_polls_say_of_a_silent_ipv4_neighbour_what_poll_says() {
    let silent = Address::V4([10, 0, 0, 3]);
    let refused = UdpError::Refused(SendRefusal::LocalNetwork);
    assert_eq!(
        split_polls_tell_and_send_the_same(silent, false),
        [(8000, format!("{refused:?}"))]
    );
    assert_eq!(split_polls_tell_and_send_the_same(silent, true), []);
}

/// A device that has no frame and takes none.
struct Full;

impl Device for Full {
    fn receive(&mut self, _: Time) -> Option<&[u8]> {
        None
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Time, _: usize) -> Option<&mut [u8]> {
        None
    }
    fn send(&mut self) {}
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ethernet,
            max_transmission_unit: 1514,
            ..DeviceCapabilities::default()
        }
    }
}

const fn link_address(host: u8) -> [u8; 6] {
    [2, 0, 0, 0, 1, host]
}

fn arp_reply(host: u8) -> Vec<u8> {
    let mut frame = [ME, link_address(host)].concat();
    frame.extend_from_slice(&[8, 6, 0, 1, 8, 0, 6, 4, 0, 2]);
    frame.extend_from_slice(&link_address(host));
    frame.extend_from_slice(&[10, 0, 0, host]);
    frame.extend_from_slice(&ME);
    frame.extend_from_slice(&[10, 0, 0, 1]);
    frame.resize(60, 0);
    frame
}

/// A SYN of `host` to a port of ours that nobody listens on.
fn syn(host: u8) -> Vec<u8> {
    let (from, to) = ([10, 0, 0, host], [10, 0, 0, 1]);
    let mut tcp = vec![
        15, 160, 0, 9, 0, 0, 0, 1, 0, 0, 0, 0, 0x50, 2, 64, 0, 0, 0, 0, 0,
    ];
    let sum = ones(&[&from, &to, &[0, 6, 0, 20], &tcp]);
    tcp[16..18].copy_from_slice(&sum.to_be_bytes());
    let mut frame = [ME, link_address(host)].concat();
    frame.extend_from_slice(&[8, 0]);
    frame.extend_from_slice(&ipv4(6, 1, 0, from, to, 40));
    frame.extend_from_slice(&tcp);
    frame.resize(60, 0);
    frame
}

/// An Echo Request of `from`, sent on by the host `by` of the link.
fn echo6(by: u8, from: u128) -> Vec<u8> {
    eth_icmpv6(
        ME,
        link_address(by),
        from,
        ME6,
        vec![128, 0, 0, 0, 0, 1, 0, 1],
    )
}

/// The router's advertisement of itself for 4 s, with its link address.
fn advertisement_for_4_s() -> Vec<u8> {
    let router = link_address(200);
    let mut message = vec![134, 0, 0, 0, 64, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1];
    message.extend_from_slice(&router);
    let all_nodes = 0xff02 << 112 | 1;
    eth_icmpv6(
        [0x33, 0x33, 0, 0, 0, 1],
        router,
        ROUTER6,
        all_nodes,
        message,
    )
}

/// How many ARP requests, resets and `ICMPv6` Echo Replies are among `sent`.
fn kinds(sent: &[Vec<u8>]) -> (usize, usize, usize) {
    let count = |is: fn(&Vec<u8>) -> bool| sent.iter().filter(|f| is(f)).count();
    (
        count(|f| f[12..14] == [8, 6] && f[21] == 1),
        count(|f| f[12..14] == [8, 0] && f[23] == 6 && f[47] & 4 != 0),
        count(|f| f[12..14] == [0x86, 0xdd] && f[20] == 58 && f[54] == 129),
    )
}

/// What `net` would send at `ms`.
fn would_send(net: &OwnedNet, ms: u64) -> (usize, usize, usize) {
    let (mut net, (mut port, mut wire)) = (net.clone(), FixedPipe::pair());
    net.poll(at(ms), &mut port);
    kinds(&frames(&mut wire))
}

/// TCP puts off a reset while eight other hosts hold the places of the ARP
/// table, and a full device and an Echo Reply through a router keep it from
/// going later. When the router's time ends, that reply is given up and the
/// reset may go: `poll_at` says so after `last`, the call at that time.
fn wakes_for_the_reset(last: fn(&mut OwnedNet, Time)) {
    let (mut port, mut wire) = FixedPipe::pair();
    let mut net = host(&mut port, &mut wire);
    put(&mut wire, &advertisement_for_4_s());
    net.poll(at(5000), &mut port);
    put(&mut wire, &echo6(3, SILENT6));
    put(&mut wire, &echo6(200, BEHIND_ROUTER6));
    for ms in [5000, 6000, 7000] {
        net.poll(at(ms), &mut port);
    }

    let asked: Vec<_> = (2..10)
        .map(|host| {
            let remote = Endpoint::new(Address::V4([10, 0, 0, host]), 80);
            net.connect(remote, LocalPort::Any, TCP, TcpOptions::new())
                .unwrap()
        })
        .collect();
    frames(&mut wire);
    net.poll(at(7200), &mut port);
    assert_eq!(
        kinds(&frames(&mut wire)).0,
        8,
        "control: one lookup a place"
    );
    for host in 2..10 {
        put(&mut wire, &arp_reply(host));
    }
    net.poll(at(7200), &mut port);
    for stream in asked {
        assert!(net.abort(stream).is_ok());
    }
    net.poll(at(7201), &mut port);
    put(&mut wire, &syn(10));
    net.poll(at(7700), &mut port);
    assert_eq!(would_send(&net, 8199).0, 0, "control: the reset waits");
    assert_eq!(would_send(&net, 8200).0, 1, "control: a place is free");

    let _ = net.poll_ingress_single(at(8000), &mut super::NoFrames);
    net.poll(at(8200), &mut Full);
    assert_eq!(would_send(&net, 8200).2, 1, "control: a reply waits");
    last(&mut net, at(9000));
    assert_eq!(would_send(&net, 9000).0, 1, "control: the reset may go");
    let wake = net.poll_at(at(9000));
    assert_eq!(wake, Some(at(9000)));
}

#[test]
fn a_reset_put_off_is_due_after_a_poll_of_one_frame() {
    wakes_for_the_reset(|net, now| {
        net.poll_ingress_single(now, &mut Full);
    });
}
