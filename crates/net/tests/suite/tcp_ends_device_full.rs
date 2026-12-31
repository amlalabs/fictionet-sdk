//! A TCP connection whose time is over ends in every poll that sends, whatever frame the device
//! refused: the user timeout (RFC 9293 3.10.8), TIME-WAIT (3.6.1) and R2 (3.8.3) need no frame.
//! Through public calls alone.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use super::accept_wire::{ACK, FIN, ISS, SYN, Wire, sum};
use super::allocator::{FullNet, build_full};
use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv4Address};
use fictionet_net::error::{ConnectError, RecvError};
use fictionet_net::phy::Medium;
use fictionet_net::socket::tcp::{State, TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::{Duration, Instant};
use fictionet_net::{Net, TcpStream, UdpMetadata};

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(4096).send_bytes(4096);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(8).bytes(8192);

const OWN_MAC: [u8; 6] = [2, 0, 0, 0, 0, 1];
const PEER_MAC: [u8; 6] = [2, 0, 0, 0, 0, 2];
const OWN: [u8; 4] = [10, 0, 0, 1];
const PEER: [u8; 4] = [10, 0, 0, 9];
/// An address on the link that answers no ARP request.
const SILENT: [u8; 4] = [10, 0, 0, 99];
/// Two maximum segment lifetimes (RFC 9293 3.4.2: "the MSL is taken to be 2 minutes").
const TWO_MSL: i64 = 240_000;

/// The frame the device refuses in the poll at which the connection is over.
#[derive(Clone, Copy, Debug)]
enum Refused {
    /// The link's own: the reply to an ARP request.
    Link,
    /// The link's own, asked by a transport in the same poll: an ARP request.
    LinkAsked,
    /// IP's own: the reply to an echo request.
    Ip,
    /// UDP's.
    Udp,
    /// Another connection's segment.
    Tcp,
    /// The reset for a segment to a port with no connection.
    Reset,
}

/// What ends the connection.
#[derive(Clone, Copy, Debug)]
enum Over {
    UserTimeout,
    TimeWait,
}

#[derive(Clone, Copy, Debug)]
enum Sending {
    Poll,
    PollEgress,
}

struct Host {
    net: FullNet,
    wire: Wire,
}

fn ipv4(protocol: u8, payload: &[u8]) -> Vec<u8> {
    let mut p = vec![0x45, 0];
    p.extend((20 + payload.len() as u16).to_be_bytes());
    p.extend([0, 0, 0x40, 0, 64, protocol, 0, 0]);
    p.extend(PEER);
    p.extend(OWN);
    let check = sum(&[&p]);
    p[10..12].copy_from_slice(&check.to_be_bytes());
    p.extend(payload);
    p
}

fn echo_request() -> Vec<u8> {
    let mut m = vec![8, 0, 0, 0, 0, 7, 0, 1];
    let check = sum(&[&m]);
    m[2..4].copy_from_slice(&check.to_be_bytes());
    ipv4(1, &m)
}

/// A segment of the peer from its port 80 with no text.
fn segment(port: u16, seq: u32, ack: u32, flags: u8) -> Vec<u8> {
    let mut s = Vec::new();
    s.extend(80u16.to_be_bytes());
    s.extend(port.to_be_bytes());
    s.extend(seq.to_be_bytes());
    s.extend(ack.to_be_bytes());
    s.extend([0x50, flags, 0x10, 0, 0, 0, 0, 0]);
    let len = (s.len() as u16).to_be_bytes();
    let check = sum(&[&PEER, &OWN, &[0, 6], &len, &s]);
    s[16..18].copy_from_slice(&check.to_be_bytes());
    ipv4(6, &s)
}

/// The peer's ARP request (1) for the host's address, or its reply (2).
fn arp(operation: u8) -> Vec<u8> {
    let (to, target) = if operation == 1 {
        ([0xff; 6], [0; 6])
    } else {
        (OWN_MAC, OWN_MAC)
    };
    let mut f = to.to_vec();
    f.extend(PEER_MAC);
    f.extend([8, 6, 0, 1, 8, 0, 6, 4, 0, operation]);
    f.extend(PEER_MAC);
    f.extend(PEER);
    f.extend(target);
    f.extend(OWN);
    f.resize(60, 0);
    f
}

impl Host {
    fn new(medium: Medium) -> Self {
        let mut wire = Wire::new(medium);
        let hardware = match medium {
            Medium::Ip => HardwareAddress::Ip,
            _ => HardwareAddress::Ethernet(EthernetAddress(OWN_MAC)),
        };
        let mut net = build_full(
            Net::builder(hardware, super::secrets_of(1, 1))
                .tcp_capacity(4)
                .udp_capacity(2),
            &mut wire,
        );
        net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap()])
            .unwrap();
        if matches!(medium, Medium::Ethernet) {
            net.learn_neighbor(Ipv4Address::new(10, 0, 0, 9), EthernetAddress(PEER_MAC));
        }
        Self { net, wire }
    }

    fn poll(&mut self, ms: i64) {
        self.net.poll(Instant::from_millis(ms), &mut self.wire);
    }

    fn arrives(&mut self, packet: &[u8]) {
        let frame = match self.wire.medium {
            Medium::Ip => packet.to_vec(),
            _ => {
                let mut f = OWN_MAC.to_vec();
                f.extend(PEER_MAC);
                f.extend([8, 0]);
                f.extend(packet);
                f
            }
        };
        self.wire.rx.push(frame);
    }

    /// Whether an ARP request for the peer's address was written.
    fn asked_for_peer(&self) -> bool {
        matches!(self.wire.medium, Medium::Ethernet)
            && (self.wire.tx.iter())
                .any(|f| f[12..14] == [8, 6] && f[20..22] == [0, 1] && f[38..42] == PEER)
    }

    /// The TCP segments written since the last call, as (source port, SEQ, octets of text).
    fn segments(&mut self) -> Vec<(u16, u32, usize)> {
        let head = if matches!(self.wire.medium, Medium::Ip) {
            0
        } else {
            14
        };
        core::mem::take(&mut self.wire.tx)
            .iter()
            .filter(|f| (head == 0 || f[12..14] == [8, 0]) && f[head + 9] == 6)
            .map(|f| {
                let s = &f[head + 20..];
                let total = usize::from(u16::from_be_bytes([f[head + 2], f[head + 3]]));
                (
                    u16::from_be_bytes([s[0], s[1]]),
                    u32::from_be_bytes(s[4..8].try_into().unwrap()),
                    total - 20 - usize::from(s[12] >> 4) * 4,
                )
            })
            .collect()
    }

    /// An open connection from `port`, and the next octet it sends.
    fn open(&mut self, port: u16) -> (TcpStream, u32) {
        let stream = self
            .net
            .connect(
                Endpoint::new(Address::V4([10, 0, 0, 9]), 80),
                port,
                TCP,
                TcpOptions::new(),
            )
            .unwrap();
        self.poll(1);
        let (_, iss, _) = self.segments()[0];
        let next = iss.wrapping_add(1);
        self.arrives(&segment(port, ISS, next, SYN | ACK));
        self.poll(2);
        self.wire.tx.clear();
        assert_eq!(self.state(&stream), State::Established);
        (stream, next)
    }

    fn state(&self, stream: &TcpStream) -> State {
        self.net.tcp(stream).status().unwrap().state
    }
}

/// The state of a connection after the one sending poll at the time it is over, and the
/// lengths the device refused in it. `room` is false when the device lends none.
fn life(
    refused: Refused,
    over: Over,
    sending: Sending,
    first: bool,
    room: bool,
) -> (State, Vec<usize>) {
    let medium = match refused {
        Refused::Link | Refused::LinkAsked => Medium::Ethernet,
        _ => Medium::Ip,
    };
    let mut host = Host::new(medium);
    let udp = host.net.bind_udp(5000, UDP, UdpOptions::new()).unwrap();
    // The two connections stand in either order.
    let ((ends, next), (other, _)) = if first {
        let ends = host.open(40_000);
        (ends, host.open(40_001))
    } else {
        let other = host.open(40_001);
        (host.open(40_000), other)
    };
    let at = match over {
        Over::UserTimeout => {
            let options = host
                .net
                .tcp(&ends)
                .options()
                .unwrap()
                .timeout(Some(Duration::from_millis(500)));
            host.net.tcp_mut(&ends).set_options(options).unwrap();
            host.net.tcp_mut(&ends).send(b"hello").unwrap();
            host.poll(10);
            assert_eq!(host.state(&ends), State::Established);
            10_000
        }
        Over::TimeWait => {
            host.net.tcp_mut(&ends).shutdown().unwrap();
            host.poll(10);
            host.arrives(&segment(
                40_000,
                ISS.wrapping_add(1),
                next.wrapping_add(1),
                FIN | ACK,
            ));
            host.poll(11);
            assert_eq!(host.state(&ends), State::TimeWait);
            11 + TWO_MSL + 2
        }
    };
    let now = Instant::from_millis(at);
    // What the device refuses is owed before the sending poll.
    match refused {
        Refused::Link => host.wire.rx.push(arp(1)),
        Refused::Ip => host.arrives(&echo_request()),
        Refused::Reset => host.arrives(&segment(9, 1, 1, ACK)),
        Refused::Udp => {
            let to = UdpMetadata::from(Endpoint::new(Address::V4([10, 0, 0, 9]), 9000));
            host.net.udp_mut(&udp).send_to(b"hi", to).unwrap();
        }
        Refused::LinkAsked => {
            let silent = Address::V4([SILENT[0], SILENT[1], SILENT[2], SILENT[3]]);
            let to = UdpMetadata::from(Endpoint::new(silent, 9000));
            host.net.udp_mut(&udp).send_to(b"hi", to).unwrap();
        }
        Refused::Tcp => {
            assert_eq!(host.net.tcp_mut(&other).send(b"more").unwrap(), 4);
        }
    }
    while !host.wire.rx.is_empty() {
        let _ = host
            .net
            .poll_ingress_single(Instant::from_millis(at - 1), &mut host.wire);
    }
    assert!(host.wire.refused.is_empty());
    host.wire.tx.clear();
    host.wire.room = if room { usize::MAX } else { 0 };
    match sending {
        Sending::Poll => host.net.poll(now, &mut host.wire),
        Sending::PollEgress => host.net.poll_egress(now, &mut host.wire),
    };
    (host.state(&ends), core::mem::take(&mut host.wire.refused))
}

const REFUSED: [Refused; 6] = [
    Refused::Link,
    Refused::LinkAsked,
    Refused::Ip,
    Refused::Udp,
    Refused::Tcp,
    Refused::Reset,
];

/// The lives in which the connection is still there after the poll.
fn still_open(room: bool) -> Vec<String> {
    let mut open = Vec::new();
    for refused in REFUSED {
        for over in [Over::UserTimeout, Over::TimeWait] {
            for sending in [Sending::Poll, Sending::PollEgress] {
                for first in [true, false] {
                    let (state, lengths) = life(refused, over, sending, first, room);
                    assert_eq!(lengths.is_empty(), room, "{refused:?} {over:?} {sending:?}");
                    if state != State::Closed {
                        open.push(format!(
                            "{refused:?} {over:?} {sending:?} {first}: {state:?}"
                        ));
                    }
                }
            }
        }
    }
    open
}

#[test]
fn a_poll_with_room_ends_each_connection_whose_time_is_over() {
    assert_eq!(still_open(true), Vec::<String>::new());
}

#[test]
fn a_connection_whose_time_is_over_ends_whatever_frame_the_device_refuses() {
    assert_eq!(still_open(false), Vec::<String>::new());
}

/// More than any frame in front has.
const TEXT: [u8; 100] = [7; 100];

/// An open connection whose one segment is lost, and a device that takes nothing from then on.
struct Lost {
    host: Host,
    stream: TcpStream,
    port: u16,
    /// The frame that stands before the connection's own in every poll, if any.
    front: Option<Refused>,
    medium: Medium,
}

impl Lost {
    fn new(medium: Medium, front: Option<Refused>) -> Self {
        let mut host = Host::new(medium);
        let port = 40_000;
        let (stream, _) = host.open(port);
        host.net.tcp_mut(&stream).send(&TEXT).unwrap();
        host.poll(10);
        assert_eq!(host.segments().len(), 1);
        host.wire.room = 0;
        Self {
            host,
            stream,
            port,
            front,
            medium,
        }
    }

    fn poll(&mut self, ms: i64) {
        match self.front {
            None => {}
            Some(Refused::Link) => self.host.wire.rx.push(arp(1)),
            Some(_) => self.host.arrives(&echo_request()),
        }
        self.host.poll(ms);
        // The first frame refused is the one in front.
        if self.front.is_some() {
            // An Ethernet frame has 60 octets at least.
            let length = if matches!(self.medium, Medium::Ip) {
                28
            } else {
                60
            };
            assert_eq!(self.host.wire.refused.first(), Some(&length));
        }
        self.host.wire.refused.clear();
        // The next poll asked for is no earlier one.
        if self.host.wire.room == 0 {
            let now = Instant::from_millis(ms);
            assert!(
                self.host.net.poll_at(now).is_none_or(|at| at >= now),
                "{ms}"
            );
        }
    }

    /// When the connection ends, and what RECEIVE then says.
    fn ends(&mut self) -> Option<(i64, Result<usize, RecvError>)> {
        for ms in (100..5_000_000).step_by(100) {
            self.poll(ms);
            if self.host.state(&self.stream) == State::Closed {
                let read = self.host.net.tcp_mut(&self.stream).recv(&mut [0; 8]);
                return Some((ms, read));
            }
        }
        None
    }

    /// The device is full for `blocked` milliseconds and then has room: when the segment goes
    /// in the time after, the peer acknowledging the last one. The program polls every
    /// millisecond, or only when `poll_at` says.
    fn goes_again(&mut self, blocked: i64, when_asked: bool) -> Vec<i64> {
        for ms in (100..blocked).step_by(100) {
            self.poll(ms);
        }
        self.host.wire.room = usize::MAX;
        let mut times = Vec::new();
        let mut ms = if when_asked { blocked - 100 } else { blocked };
        while ms < blocked + 200_000 && times.len() < 3 {
            if when_asked {
                let asked = self.host.net.poll_at(Instant::from_millis(ms)).unwrap();
                ms = asked.total_millis();
            }
            self.host.poll(ms);
            if self.host.asked_for_peer() {
                self.host.wire.rx.push(arp(2));
                self.host.poll(ms);
            }
            for (_, seq, octets) in self.host.segments() {
                assert_eq!(octets, TEXT.len());
                times.push(ms);
                if times.len() == 3 {
                    let last = seq.wrapping_add(TEXT.len() as u32);
                    self.host
                        .arrives(&segment(self.port, ISS.wrapping_add(1), last, ACK));
                    self.host.poll(ms);
                    assert!(self.host.segments().is_empty());
                }
            }
            if !when_asked {
                ms += 1;
            }
        }
        assert_eq!(self.host.state(&self.stream), State::Established);
        let status = self.host.net.tcp(&self.stream).status().unwrap();
        assert_eq!(status.send_queue, 0);
        times
    }
}

/// With no user timeout set, a connection whose segment is lost ends once its retransmissions
/// are used up (RFC 9293 3.8.3, R2), at the same time whatever frame stands before its own.
#[test]
fn a_connection_ends_at_r2_whatever_frame_the_device_refuses_first() {
    let own = Lost::new(Medium::Ip, None).ends();
    let (at, read) = own.unwrap();
    assert_eq!(read, Err(RecvError::TimedOut));
    println!("its own frame refused: TimedOut at {at} ms");
    for (medium, front) in [
        (Medium::Ethernet, None),
        (Medium::Ethernet, Some(Refused::Link)),
        (Medium::Ethernet, Some(Refused::Ip)),
        (Medium::Ip, Some(Refused::Ip)),
    ] {
        assert_eq!(Lost::new(medium, front).ends(), own, "{medium:?} {front:?}");
    }
}

/// A connection behind a refused frame of the link or of IP goes on, once the device has room,
/// as one whose own segment was refused: the segment goes again and is acknowledged.
#[test]
fn a_segment_behind_a_refused_frame_goes_again_as_one_refused_itself() {
    for blocked in [300, 5_000, 60_000] {
        for when_asked in [false, true] {
            let own = Lost::new(Medium::Ip, None).goes_again(blocked, when_asked);
            println!("full for {blocked} ms, {when_asked}: the segment goes at {own:?}");
            assert_eq!(own.len(), 3);
            for (medium, front) in [
                (Medium::Ethernet, None),
                (Medium::Ethernet, Some(Refused::Link)),
                (Medium::Ethernet, Some(Refused::Ip)),
                (Medium::Ip, Some(Refused::Ip)),
            ] {
                let again = Lost::new(medium, front).goes_again(blocked, when_asked);
                assert_eq!(
                    again, own,
                    "{blocked} ms, {when_asked}, {medium:?} {front:?}"
                );
            }
        }
    }
}

/// A connection whose SYN waits for the address of a neighbor that never answers is one the
/// layers below put off. With the device full, only the ARP request is refused, in every poll.
#[test]
fn a_connection_put_off_behind_a_refused_arp_request_ends_too() {
    for timeout in [None, Some(Duration::from_millis(500))] {
        let mut host = Host::new(Medium::Ethernet);
        host.wire.room = 0;
        let to = Address::V4([SILENT[0], SILENT[1], SILENT[2], SILENT[3]]);
        let stream = host
            .net
            .connect(Endpoint::new(to, 80), 40_000, TCP, TcpOptions::new())
            .unwrap();
        let options = host.net.tcp(&stream).options().unwrap().timeout(timeout);
        host.net.tcp_mut(&stream).set_options(options).unwrap();
        let end = (100..5_000_000).step_by(100).find(|&ms| {
            host.poll(ms);
            host.state(&stream) == State::Closed
        });
        assert!(host.wire.refused.iter().all(|&length| length == 60));
        println!("user timeout {timeout:?}: ended at {end:?} ms");
        assert!(end.is_some());
    }
}

/// A removed socket in TIME-WAIT frees its place when two MSL end in a poll
/// whose link frame the device refuses, with no other TCP work in that poll.
#[test]
fn a_removed_time_wait_socket_frees_its_place_behind_a_refused_frame() {
    let mut wire = Wire::new(Medium::Ethernet);
    let mut net = build_full(
        Net::builder(
            HardwareAddress::Ethernet(EthernetAddress(OWN_MAC)),
            super::secrets_of(1, 1),
        )
        .tcp_capacity(1)
        .udp_capacity(1),
        &mut wire,
    );
    net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap()])
        .unwrap();
    net.learn_neighbor(Ipv4Address::new(10, 0, 0, 9), EthernetAddress(PEER_MAC));
    let mut host = Host { net, wire };
    let (stream, next) = host.open(40_000);
    host.net.tcp_mut(&stream).shutdown().unwrap();
    host.poll(10);
    host.arrives(&segment(
        40_000,
        ISS.wrapping_add(1),
        next.wrapping_add(1),
        FIN | ACK,
    ));
    host.poll(11);
    assert_eq!(host.state(&stream), State::TimeWait);
    host.net.close(stream).unwrap();
    host.poll(12);
    // The single TCP place is still held by the removed TIME-WAIT row.
    assert!(matches!(
        host.net.connect(
            Endpoint::new(Address::V4([10, 0, 0, 9]), 80),
            40_001,
            TCP,
            TcpOptions::new()
        ),
        Err(ConnectError::Full)
    ));
    // Queue an ARP request before two MSL end so the sending poll refuses the
    // link's ARP reply before TCP's turn runs.
    let at = 11 + TWO_MSL + 2;
    host.wire.rx.push(arp(1));
    while !host.wire.rx.is_empty() {
        let _ = host
            .net
            .poll_ingress_single(Instant::from_millis(at - 1), &mut host.wire);
    }
    host.wire.tx.clear();
    host.wire.room = 0;
    let _ = host
        .net
        .poll_egress(Instant::from_millis(at), &mut host.wire);
    assert!(!host.wire.refused.is_empty());
    // Two MSL ran out in `InterfaceOf::full`, so `finish_egress_poll` must have
    // swept the leaving row and freed its place.
    let reopened = host
        .net
        .connect(
            Endpoint::new(Address::V4([10, 0, 0, 9]), 80),
            40_001,
            TCP,
            TcpOptions::new(),
        )
        .expect("removed TIME-WAIT socket should have freed its place");
    host.net.close(reopened).unwrap();
}

#[test]
fn first_syn_can_go_after_its_timer_backs_off() {
    use fictionet_net::Route;

    let mut host = Host::new(Medium::Ip);
    let gateway = Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, 9));
    host.net.set_routes(&[gateway]).unwrap();
    let remote = Endpoint::new(Address::V4([10, 0, 1, 9]), 80);
    let stream = host
        .net
        .connect(remote, 40_000, TCP, TcpOptions::new())
        .unwrap();
    host.net.set_routes(&[]).unwrap();

    let wake = |host: &mut Host, ms| {
        host.net
            .poll_at(Instant::from_millis(ms))
            .map(|at| at.total_millis())
    };
    host.poll(0);
    assert!(host.segments().is_empty());
    assert_eq!(wake(&mut host, 0), Some(1000));
    host.poll(1000);
    assert!(host.segments().is_empty());
    assert!(host.wire.refused.is_empty());
    assert_eq!(wake(&mut host, 1000), Some(3000));

    host.net.set_routes(&[gateway]).unwrap();
    host.poll(1001);
    assert_eq!(host.wire.tx.len(), 1);
    assert_ne!(host.wire.tx[0][33] & SYN, 0);
    assert_eq!(host.segments().len(), 1);
    assert_eq!(wake(&mut host, 1001), Some(3001));

    host.poll(2002);
    assert!(host.segments().is_empty());
    assert_eq!(host.state(&stream), State::SynSent);
    assert_eq!(wake(&mut host, 2002), Some(3001));
    host.poll(3001);
    assert_eq!(host.segments().len(), 1);
}

/// What a connection sends for the first time while the device takes nothing.
#[derive(Clone, Copy, Debug)]
enum First {
    Syn,
    SynIpv6,
    SynAck,
    Text,
    Fin,
}

/// When the connection whose segment is not answered ends, polled every 100 ms from 100 ms on. With `room` the
/// segment goes and is lost.
fn unanswered(first: First, medium: Medium, timeout: Option<Duration>, room: bool) -> Option<i64> {
    let mut host = Host::new(medium);
    let options = TcpOptions::new().timeout(timeout);
    let full = |host: &mut Host| host.wire.room = if room { usize::MAX } else { 0 };
    let stream = match first {
        First::Syn | First::SynIpv6 => {
            full(&mut host);
            let peer = if matches!(first, First::Syn) {
                Address::V4(PEER)
            } else {
                let link = |n| Address::V6([0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, n]);
                let own = Cidr::new(link(1), 64).unwrap();
                host.net.set_ip_addrs(&[own]).unwrap();
                link(9)
            };
            Some(
                host.net
                    .connect(Endpoint::new(peer, 80), 40_000, TCP, options)
                    .unwrap(),
            )
        }
        First::SynAck => {
            let _listener = host.net.listen(40_000, 1, TCP, options).unwrap();
            full(&mut host);
            host.arrives(&segment(40_000, ISS, 0, SYN));
            None
        }
        First::Text | First::Fin => {
            let (stream, _) = host.open(40_000);
            host.net.tcp_mut(&stream).set_options(options).unwrap();
            full(&mut host);
            if matches!(first, First::Text) {
                host.net.tcp_mut(&stream).send(&TEXT).unwrap();
            } else {
                host.net.tcp_mut(&stream).shutdown().unwrap();
            }
            Some(stream)
        }
    };
    (100..5_000_000).step_by(100).find(|&ms| {
        host.poll(ms);
        match &stream {
            Some(stream) => host.state(stream) == State::Closed,
            // Nothing is due once the half-open connection is over.
            None => host.net.poll_at(Instant::from_millis(ms)).is_none(),
        }
    })
}

/// The device has no link that asks for a neighbor's address again, so the time is the segment's own.
#[test]
fn a_segment_that_never_finds_room_ends_its_connection_as_a_lost_one_does() {
    for first in [
        First::Syn,
        First::SynIpv6,
        First::SynAck,
        First::Text,
        First::Fin,
    ] {
        for timeout in [None, Some(500), Some(20_000)] {
            let limit = timeout.map(Duration::from_millis);
            let lost = unanswered(first, Medium::Ip, limit, true);
            println!("{first:?} {timeout:?}: {lost:?}");
            assert!(lost.is_some());
            let waits = unanswered(first, Medium::Ip, limit, false);
            assert_eq!(waits, lost, "{first:?} {timeout:?}");
            // The link owes an ARP request from some time on, which no half-open connection shows.
            if !matches!(first, First::SynIpv6 | First::SynAck) {
                let waits = unanswered(first, Medium::Ethernet, limit, false);
                assert_eq!(waits, lost, "{first:?} {timeout:?} on Ethernet");
            }
        }
    }
}

/// A SYN that found no room goes in the first poll with room, in the same millisecond too, and
/// one timeout counted in a late poll does not end the dial.
#[test]
fn a_syn_that_found_no_room_goes_as_soon_as_there_is_some() {
    for (full, room) in [(1, 1), (1, 2), (60_000, 60_000), (1, 3_600_000)] {
        let mut host = Host::new(Medium::Ip);
        host.wire.room = 0;
        let to = Endpoint::new(Address::V4(PEER), 80);
        let stream = host
            .net
            .connect(to, 40_000, TCP, TcpOptions::new())
            .unwrap();
        for ms in (1..=full).step_by(100).chain([full]) {
            host.poll(ms);
        }
        host.wire.room = usize::MAX;
        host.poll(room);
        let sent = host.segments();
        assert_eq!(sent.len(), 1, "full at {full} ms, room at {room} ms");
        let next = sent[0].1.wrapping_add(1);
        host.arrives(&segment(40_000, ISS, next, SYN | ACK));
        host.poll(room);
        assert_eq!(host.state(&stream), State::Established);
    }
}

/// Four connections write while the device takes nothing, and then it takes one frame in each
/// poll: each has its turn.
#[test]
fn a_full_device_leaves_the_turns_as_they_were() {
    let mut host = Host::new(Medium::Ip);
    let streams = [40_000, 40_001, 40_002, 40_003].map(|port| host.open(port).0);
    host.wire.room = 0;
    for stream in &streams {
        host.net.tcp_mut(stream).send(&TEXT).unwrap();
    }
    let mut turns = Vec::new();
    for ms in 10..14 {
        host.poll(ms);
        host.wire.room = 1;
        host.poll(ms);
        assert_eq!(host.wire.room, 0);
        turns.push(host.segments()[0].0);
        for stream in &streams {
            host.net.tcp_mut(stream).send(&TEXT).unwrap();
        }
    }
    turns.sort_unstable();
    assert_eq!(turns, [40_000, 40_001, 40_002, 40_003]);
}
