//! An ICMP error owed to an on-link host while every neighbour place is
//! taken by a host that does not answer. The link starts no lookup for it,
//! and the network must rest until a place can come free: `poll_at` is in
//! the future, no poll repeats at one moment, and sends that need no
//! neighbour still go. IPv4 (ARP) and IPv6 (Neighbor Discovery).

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv6Address};
use fictionet_net::phy::Device;
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet};

use super::support::fixed_pipe::FixedPipe;

const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(2048);

/// How many hosts can be looked up at once. Were it more, the control that
/// nothing is sent for the error's host would fail.
const PLACES: u8 = 8;
/// The payload of the datagram that draws the error.
const TO_CLOSED_PORT: &[u8] = b"to a closed port";
const TO_THE_GROUP: &[u8] = b"to the group";

pub fn on_link(v6: bool, host: u8) -> Address {
    if v6 {
        Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, u16::from(host)))
    } else {
        Address::V4([10, 0, 0, host])
    }
}

/// The host `host` on `port` at 0 ms.
fn host_on(v6: bool, host: u8, port: &mut FixedPipe) -> OwnedNet {
    let hardware = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, host]));
    let mut net = Net::builder(hardware, super::secrets_of(u64::from(host), host))
        .neighbors(8)
        .udp_capacity(1 + usize::from(PLACES))
        .build(port, Instant::ZERO)
        .unwrap();
    let prefix = if v6 { 64 } else { 24 };
    net.set_ip_addrs(&[Cidr::new(on_link(v6, host), prefix).unwrap()])
        .unwrap();
    net
}

/// The frames waiting at `end`.
pub fn frames(end: &mut FixedPipe) -> Vec<Vec<u8>> {
    core::iter::from_fn(|| end.receive(Instant::ZERO).map(<[u8]>::to_vec)).collect()
}

pub fn put(end: &mut FixedPipe, frame: &[u8]) {
    end.transmit(Instant::ZERO, frame.len())
        .unwrap()
        .copy_from_slice(frame);
    end.send();
}

fn holds(frame: &[u8], payload: &[u8]) -> bool {
    frame.windows(payload.len()).any(|w| w == payload)
}

/// The frame with which host 2 sends a datagram to a port of host 1 that no
/// socket has, read off the wire between two networks.
fn to_closed_port(v6: bool) -> Vec<u8> {
    let ((mut port1, mut wire1), (mut port2, mut wire2)) = (FixedPipe::pair(), FixedPipe::pair());
    let (mut one, mut two) = (host_on(v6, 1, &mut port1), host_on(v6, 2, &mut port2));
    let socket = two.bind_udp(9, UDP, UdpOptions::new()).unwrap();
    for ms in (0..10_000).step_by(10) {
        let now = Instant::from_millis(ms);
        if ms == 5000 {
            two.udp_mut(&socket)
                .send_to(TO_CLOSED_PORT, Endpoint::new(on_link(v6, 1), 40_200))
                .unwrap();
        }
        one.poll(now, &mut port1);
        two.poll(now, &mut port2);
        for frame in frames(&mut wire1) {
            put(&mut wire2, &frame);
        }
        for frame in frames(&mut wire2) {
            if holds(&frame, TO_CLOSED_PORT) {
                return frame;
            }
            put(&mut wire1, &frame);
        }
    }
    panic!("host 2 sent no datagram");
}

fn rests(v6: bool) {
    let (mut port, mut wire) = FixedPipe::pair();
    let mut net = host_on(v6, 1, &mut port);
    let socket = net.bind_udp(40_000, UDP, UdpOptions::new()).unwrap();
    // An IPv6 address is the host's once its uniqueness test has ended.
    for ms in (0..5000).step_by(10) {
        net.poll(Instant::from_millis(ms), &mut port);
        frames(&mut wire);
    }

    // Sends to as many silent hosts as there are neighbour places.
    let now = Instant::from_millis(5000);
    for host in 0..PLACES {
        let socket = net
            .bind_udp(41_000 + u16::from(host), UDP, UdpOptions::new())
            .unwrap();
        let silent = Endpoint::new(on_link(v6, 100 + host), 9000);
        net.udp_mut(&socket).send_to(b"anyone", silent).unwrap();
    }
    net.poll(now, &mut port);
    let lookups = frames(&mut wire).len();
    assert_eq!(lookups, usize::from(PLACES), "control: one lookup a place");

    put(&mut wire, &to_closed_port(v6));
    net.poll(now, &mut port);
    assert!(
        port.receive(now).is_none(),
        "control: the datagram was read"
    );
    let sent = frames(&mut wire).len();
    assert_eq!(sent, 0, "control: no place is free for the error's host");
    let wake = net.poll_at(now);
    assert!(
        wake.is_some_and(|at| at > now),
        "asks for {wake:?} at {now:?}"
    );
    for _ in 0..5 {
        net.poll(now, &mut port);
        assert_eq!(net.poll_at(now), wake, "the time asked for stays");
    }

    // A multicast datagram needs no neighbour place.
    let group = if v6 {
        Address::from(Ipv6Address::new(0xff05, 0, 0, 0, 0, 0, 0, 0x99))
    } else {
        Address::V4([239, 0, 0, 9])
    };
    net.udp_mut(&socket)
        .send_to(TO_THE_GROUP, Endpoint::new(group, 9000))
        .unwrap();
    net.poll(now, &mut port);
    let went = frames(&mut wire).iter().any(|f| holds(f, TO_THE_GROUP));
    assert!(went, "UDP gets its turn");

    // Driven by `poll_at` alone, no moment is asked for twice in a row.
    let (mut at, mut polls) = (now, 0);
    while let Some(then) = net.poll_at(at) {
        assert!(then > at, "asks for {then:?} at {at:?}");
        if then > Instant::from_millis(15_000) {
            break;
        }
        at = then;
        net.poll(at, &mut port);
        frames(&mut wire);
        polls += 1;
        assert!(polls < 1000, "{polls} polls by {at:?}");
    }
}

#[test]
fn an_icmp_error_with_no_arp_place_free_lets_the_network_rest() {
    rests(false);
}

#[test]
fn an_icmpv6_error_with_no_neighbour_place_free_lets_the_network_rest() {
    rests(true);
}
