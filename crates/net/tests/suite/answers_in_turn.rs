//! What the network asks of the host and what the host's program sends go in
//! turn. A device that takes one frame a poll has something to answer before
//! each: the program's frames still go, and so do the answers.

use super::accept_wire::{ACK, ISS, SYN, Wire, peer, read, sum};
use super::put_off::{HOST, PEER, arp_request, frame, ipv4, mac};
use fictionet_core::{Address, Cidr, Endpoint, Time};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::phy::Medium;
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::{Net, OwnedNet, Route, TcpStream, UdpSocket};

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(4096).send_bytes(4096);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(8).bytes(8192);

const HOST6: [u8; 16] = [0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];
const PEER6: [u8; 16] = [0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9];

fn icmpv6(mut message: Vec<u8>) -> Vec<u8> {
    let len = message.len() as u8;
    let check = sum(&[&PEER6, &HOST6, &[0, len, 0, 58], &message]);
    message[2..4].copy_from_slice(&check.to_be_bytes());
    let head = [0x60, 0, 0, 0, 0, len, 58, 255];
    frame(0x86dd, &[&head[..], &PEER6, &HOST6, &message].concat())
}

fn echo_request() -> Vec<u8> {
    let mut message = [8, 0, 0, 0, 0, 1, 0, 1];
    let check = sum(&[&message]);
    message[2..4].copy_from_slice(&check.to_be_bytes());
    ipv4(PEER, 1, &message)
}

fn echo_request6() -> Vec<u8> {
    icmpv6(vec![128, 0, 0, 0, 0, 1, 0, 1])
}

fn solicitation() -> Vec<u8> {
    let head = [135, 0, 0, 0, 0, 0, 0, 0];
    icmpv6([&head[..], &HOST6, &[1, 1], &mac(9)].concat())
}

/// A datagram to a port no socket has: IP owes a Port Unreachable.
fn stray_datagram() -> Vec<u8> {
    ipv4(PEER, 17, &[0, 7, 0, 99, 0, 8, 0, 0])
}

/// What a frame of the host is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Sent {
    /// A SYN, text on a connection or a datagram.
    Dial,
    Text,
    Datagram,
    /// An ARP request or a solicitation for a neighbor.
    Lookup,
    /// The solicitation that tests an address of the host.
    Test,
    /// An answer to the network.
    Answer,
}

fn told(f: &[u8]) -> Sent {
    match (u16::from_be_bytes([f[12], f[13]]), f[23]) {
        (0x0800, 6) if read(&f[14..]).unwrap().1.flags == SYN => Sent::Dial,
        (0x0800, 6) => Sent::Text,
        (0x0800, 17) => Sent::Datagram,
        (0x0806, _) if f[21] == 1 => Sent::Lookup,
        (0x86dd, _) if f[54] == 135 && f[22..38] == [0; 16] => Sent::Test,
        (0x86dd, _) if f[54] == 135 => Sent::Lookup,
        _ => Sent::Answer,
    }
}

struct Host {
    net: OwnedNet,
    wire: Wire,
    /// In milliseconds.
    now: u64,
    open: TcpStream,
    socket: UdpSocket,
}

impl Host {
    /// A host whose addresses are tested, that knows the peer's link address
    /// and has a connection with it.
    fn new() -> Self {
        let mut wire = Wire::new(Medium::Ethernet);
        let hardware = HardwareAddress::Ethernet(EthernetAddress(mac(1)));
        let mut net = Net::builder(hardware, super::secrets_of(1, 1))
            .build(&mut wire, Time::ZERO)
            .unwrap();
        net.set_ip_addrs(&[
            Cidr::new(Address::V4(HOST), 24).unwrap(),
            Cidr::new(Address::V6(HOST6), 64).unwrap(),
        ])
        .unwrap();
        let socket = net.bind_udp(1000, UDP, UdpOptions::new()).unwrap();
        let open = Self::connect(&mut net, PEER, 80);
        let mut host = Self {
            net,
            wire,
            now: 0,
            open,
            socket,
        };
        host.wire.rx.extend([arp_request(), solicitation()]);
        host.poll();
        let syn = host.wire.tx.iter().find(|f| told(f) == Sent::Dial).unwrap();
        let (port, syn) = read(&syn[14..]).unwrap();
        let answer = peer(port, ISS, syn.seq.wrapping_add(1), SYN | ACK, 60_000, b"");
        host.wire.rx.push(frame(0x0800, &answer));
        // The router solicitations end after 8 seconds.
        while host.now < 20_000 {
            host.now += 10;
            host.poll();
        }
        host.wire.rx.extend([arp_request(), solicitation()]);
        host.poll();
        host.wire.tx.clear();
        host
    }

    fn connect(net: &mut OwnedNet, to: [u8; 4], port: u16) -> TcpStream {
        let to = Endpoint::new(Address::V4(to), port);
        net.connect(to, LocalPort::Any, TCP, TcpOptions::new())
            .unwrap()
    }

    fn poll(&mut self) {
        self.net.poll(Time::from_millis(self.now), &mut self.wire);
    }

    /// What goes in `polls` polls, `ms` apart, when `asked` comes before each
    /// and the device takes one frame in each.
    fn among(&mut self, asked: &[Vec<u8>], polls: usize, ms: u64) -> Vec<Sent> {
        for _ in 0..polls {
            self.now += ms;
            self.wire.rx.extend_from_slice(asked);
            self.wire.room = 1;
            self.poll();
        }
        self.wire.tx.drain(..).map(|f| told(&f)).collect()
    }
}

/// Before each poll comes `asked`. A dial, text on an open connection and a
/// datagram all go, each after no more than one answer, and between two of them
/// an answer goes.
fn go_in_turn(asked: &[Vec<u8>], ms: u64) {
    let mut host = Host::new();
    // The answers have the turn at first.
    host.among(asked, 1, ms);
    host.net.tcp_mut(&host.open).send(&[7; 1000]).unwrap();
    let _dial = Host::connect(&mut host.net, PEER, 81);
    let to = (Address::V4(PEER), 2000);
    host.net.udp_mut(&host.socket).send_to(&[7], to).unwrap();
    let sent = host.among(asked, 6, ms);
    println!("{sent:?}");
    for what in [Sent::Dial, Sent::Text, Sent::Datagram] {
        assert!(sent.contains(&what), "no {what:?}: {sent:?}");
    }
    for two in sent.windows(2) {
        let answers = two.iter().filter(|s| **s == Sent::Answer).count();
        assert_eq!(answers, 1, "{sent:?}");
    }
}

#[test]
fn echo_replies_and_the_program_go_in_turn() {
    go_in_turn(&[echo_request()], 1);
}

#[test]
fn ipv6_echo_replies_and_the_program_go_in_turn() {
    go_in_turn(&[echo_request6()], 1);
}

#[test]
fn arp_replies_and_the_program_go_in_turn() {
    go_in_turn(&[arp_request()], 1);
}

#[test]
fn neighbor_advertisements_and_the_program_go_in_turn() {
    go_in_turn(&[solicitation()], 1);
}

/// The limit on ICMP errors lets one go every 100 milliseconds.
#[test]
fn port_unreachables_and_the_program_go_in_turn() {
    go_in_turn(&[stray_datagram()], 100);
}

#[test]
fn two_kinds_of_answers_and_the_program_go_in_turn() {
    go_in_turn(&[arp_request(), echo_request()], 1);
}

/// The dial waits for the link address of its peer: the lookup goes among the
/// answers.
#[test]
fn the_lookup_of_a_dial_goes_among_answers() {
    for asked in [arp_request(), echo_request(), solicitation()] {
        let mut host = Host::new();
        host.among(core::slice::from_ref(&asked), 1, 1);
        let _dial = Host::connect(&mut host.net, [10, 0, 0, 8], 80);
        let sent = host.among(&[asked], 4, 1);
        println!("{sent:?}");
        assert!(sent[..2].contains(&Sent::Lookup), "{sent:?}");
    }
}

/// The host gets a new address, and its test goes among the answers and the
/// frames of the program.
#[test]
fn the_test_of_an_address_goes_among_answers() {
    for asked in [arp_request(), echo_request(), solicitation()] {
        let mut host = Host::new();
        host.among(core::slice::from_ref(&asked), 1, 1);
        let mut new = HOST6;
        new[15] = 2;
        host.net
            .set_ip_addrs(&[
                Cidr::new(Address::V4(HOST), 24).unwrap(),
                Cidr::new(Address::V6(HOST6), 64).unwrap(),
                Cidr::new(Address::V6(new), 64).unwrap(),
            ])
            .unwrap();
        host.net.tcp_mut(&host.open).send(&[7; 4000]).unwrap();
        // The test begins up to a second late (RFC 4862 section 5.4.2).
        let sent = host.among(&[asked], 1500, 1);
        println!("{} frames", sent.len());
        assert!(
            sent.contains(&Sent::Test),
            "no test in {} frames",
            sent.len()
        );
    }
}

/// The device takes no frame of more than 300 octets for a while, which it
/// may not do for good. Text of 400 octets waits, and the answers behind it
/// wait too. When the device takes long frames again, all of it goes.
#[test]
fn a_long_frame_refused_for_a_while_holds_the_answers_back() {
    let mut host = Host::new();
    host.among(&[echo_request()], 1, 1);
    host.wire.refuses = |len| len > 300;
    host.net.tcp_mut(&host.open).send(&[7; 400]).unwrap();
    assert_eq!(host.among(&[echo_request()], 1, 1), []);
    assert_eq!(host.among(&[], 50, 1), []);
    host.wire.refuses = |_| false;
    assert_eq!(host.among(&[], 2, 1), [Sent::Text, Sent::Answer]);
}

/// A route ends while the host has an answer to send in each poll. The datagram
/// that waits goes by no route that has ended, though its turn comes before the
/// answer's.
#[test]
fn a_route_that_ended_is_not_taken_between_answers() {
    for ended in [false, true] {
        let mut host = Host::new();
        let far = [192, 0, 2, 1];
        let route = Route {
            cidr: Cidr::new(Address::V4(far), 32).unwrap(),
            via_router: Address::V4(PEER),
            // IP keeps a route through the millisecond in which it ends.
            expires_at: Some(Time::from_millis(host.now + if ended { 1 } else { 2 })),
        };
        host.net.set_routes(&[route]).unwrap();
        assert_eq!(host.among(&[arp_request()], 1, 1), [Sent::Answer]);
        let to = (Address::V4(far), 2000);
        host.net.udp_mut(&host.socket).send_to(&[7], to).unwrap();
        let sent = host.among(&[arp_request()], 1, 1);
        let turn = if ended { Sent::Answer } else { Sent::Datagram };
        assert_eq!(sent, [turn]);
    }
}

/// Requests take every place for a reply before each poll, and three sockets
/// send to the host itself. A datagram inside goes when a reply has left its
/// place, and holds back neither the others nor the datagram to the peer.
#[test]
fn datagrams_inside_and_out_go_while_requests_take_every_place() {
    let mut host = Host::new();
    let asked = vec![echo_request(); 80];
    host.among(&asked, 1, 1);
    let inside: Vec<UdpSocket> = (1001..1004)
        .map(|port| host.net.bind_udp(port, UDP, UdpOptions::new()).unwrap())
        .collect();
    for (port, socket) in (1001..).zip(&inside) {
        let own = (Address::V4(HOST), port);
        host.net.udp_mut(socket).send_to(&[7], own).unwrap();
    }
    let to = (Address::V4(PEER), 2000);
    host.net.udp_mut(&host.socket).send_to(&[7], to).unwrap();
    let sent = host.among(&asked, 8, 1);
    println!("{sent:?}");
    assert!(sent.contains(&Sent::Datagram), "{sent:?}");
    for socket in &inside {
        let mut octets = [0; 8];
        host.net.udp_mut(socket).recv_from(&mut octets).unwrap();
    }
}
