//! A network copied with `clone` in the middle of its work: both copies
//! send the same frames from the same input, and neither changes the other.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::collections::VecDeque;

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv6Address};
use fictionet_net::error::{AcceptError, InvalidHandle, RecvError, SendError, UdpSendError};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{State, TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet, TcpStream, UdpSocket};

const TCP: TcpBuffers = super::memory::tcp_of(16384);
const UDP: UdpBuffers = super::memory::udp_of(8, 8192);

/// A device that owns its frames: those to receive, and those sent.
#[derive(Clone)]
pub struct Port {
    medium: Medium,
    pub rx: VecDeque<Vec<u8>>,
    sent: Vec<Vec<u8>>,
    frame: Vec<u8>,
}

impl Port {
    pub fn new(medium: Medium) -> Self {
        Self {
            medium,
            rx: VecDeque::new(),
            sent: Vec::new(),
            frame: Vec::new(),
        }
    }
}

impl Device for Port {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.frame = self.rx.pop_front()?;
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        assert!(self.sent.len() < 10_000, "runaway sending");
        self.sent.push(std::mem::take(&mut self.frame));
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: self.medium,
            max_transmission_unit: match self.medium {
                Medium::Ethernet => 1514,
                Medium::Ip => 1500,
            },
            loopback: false,
        }
    }
}

pub fn host(device: &mut Port, last: u8) -> OwnedNet {
    let hardware = match device.medium {
        Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last])),
        Medium::Ip => HardwareAddress::Ip,
    };
    let mut net = Net::builder(hardware, super::secrets_of(u64::from(last), last))
        .build(device, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[
        Cidr::new(Address::V4([10, 0, 0, last]), 24).unwrap(),
        Cidr::new(
            Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, u16::from(last))),
            64,
        )
        .unwrap(),
    ])
    .unwrap();
    net
}

/// Two hosts and the link between them, all of it owned.
#[derive(Clone)]
struct World {
    a: OwnedNet,
    b: OwnedNet,
    at_a: Port,
    at_b: Port,
    now: i64,
}

/// The program's handles, from before any copy.
#[derive(Clone)]
struct Handles {
    client: TcpStream,
    server: TcpStream,
    ua: UdpSocket,
    ub: UdpSocket,
}

/// What a run gives: every frame sent with its sender and time, each next
/// wake, and what the programs read.
#[derive(Debug, Default, PartialEq, Eq)]
struct Seen {
    frames: Vec<(char, i64, Vec<u8>)>,
    wakes: Vec<(Option<Instant>, Option<Instant>)>,
    at_server: Vec<u8>,
    at_client: Vec<u8>,
    datagrams: Vec<Vec<u8>>,
}

impl World {
    /// Polls both hosts once at the world's time and carries what they sent,
    /// except the frames `lost` picks.
    fn turn(&mut self, seen: &mut Seen, lost: &mut dyn FnMut(char, &[u8]) -> bool) {
        let now = Instant::from_millis(self.now);
        self.a.poll(now, &mut self.at_a);
        self.b.poll(now, &mut self.at_b);
        for (from, port, to) in [
            ('a', &mut self.at_a.sent, &mut self.at_b.rx),
            ('b', &mut self.at_b.sent, &mut self.at_a.rx),
        ] {
            for frame in port.drain(..) {
                seen.frames.push((from, self.now, frame.clone()));
                if !lost(from, &frame) {
                    to.push_back(frame);
                }
            }
        }
        seen.wakes.push((self.a.poll_at(now), self.b.poll_at(now)));
    }

    /// Both programs read what is ready, and the server answers with `answer`.
    fn read(&mut self, h: &Handles, seen: &mut Seen, answer: &[u8]) {
        let mut out = [0; 2000];
        while let Ok(n @ 1..) = self.b.tcp_mut(&h.server).recv(&mut out) {
            seen.at_server.extend_from_slice(&out[..n]);
        }
        let _ = self.b.tcp_mut(&h.server).send(answer);
        while let Ok(n @ 1..) = self.a.tcp_mut(&h.client).recv(&mut out) {
            seen.at_client.extend_from_slice(&out[..n]);
        }
        while let Ok((n, _)) = self.b.udp_mut(&h.ub).recv_from(&mut out) {
            seen.datagrams.push(out[..n].to_vec());
        }
    }

    /// Ten seconds of this world with `tail`, the rest of the datagram in
    /// reassembly, coming first and the server saying `answer`.
    fn finish(&mut self, h: &Handles, tail: &[u8], answer: &[u8]) -> Seen {
        let mut seen = Seen::default();
        self.at_b.rx.push_back(tail.to_vec());
        for step in 0..200 {
            self.turn(&mut seen, &mut |_, _| false);
            self.read(h, &mut seen, if step == 3 { answer } else { b"" });
            self.now += 50;
        }
        seen
    }
}

/// The octets the client sends.
fn stream() -> Vec<u8> {
    (0..12_000u32).map(|i| (i * 7 + i / 251) as u8).collect()
}

fn checksum(header: &[u8]) -> [u8; 2] {
    let mut sum: u32 = header
        .chunks(2)
        .map(|c| u32::from(u16::from_be_bytes([c[0], c[1]])))
        .sum();
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    (!(sum as u16)).to_be_bytes()
}

/// One fragment of a UDP datagram from 10.0.0.1 port 5000 to 10.0.0.2 port
/// 5001: the octets of `datagram` from `from`, the last when nothing is left.
pub fn fragment(medium: Medium, datagram: &[u8], from: usize, to: usize) -> Vec<u8> {
    let more = u16::from(to < datagram.len()) << 13;
    let mut ip = vec![0x45, 0];
    ip.extend_from_slice(&(20 + (to - from) as u16).to_be_bytes());
    ip.extend_from_slice(&[0x77, 0x77]);
    ip.extend_from_slice(&(more | (from / 8) as u16).to_be_bytes());
    ip.extend_from_slice(&[64, 17, 0, 0, 10, 0, 0, 1, 10, 0, 0, 2]);
    let sum = checksum(&ip);
    ip[10..12].copy_from_slice(&sum);
    ip.extend_from_slice(&datagram[from..to]);
    match medium {
        Medium::Ip => ip,
        Medium::Ethernet => {
            let mut frame = vec![2, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 1, 8, 0];
            frame.extend_from_slice(&ip);
            frame
        }
    }
}

/// A UDP datagram whose payload is `payload`, with no checksum.
pub fn udp(payload: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    for word in [5000, 5001, 8 + payload.len() as u16, 0] {
        out.extend_from_slice(&word.to_be_bytes());
    }
    out.extend_from_slice(payload);
    out
}

/// Two hosts in the middle of a TCP transfer: segments sent and not
/// acknowledged, one lost with others after it already held out of order,
/// both retransmission timers running, a datagram waiting to be read, two
/// waiting to be sent, and one of two fragments in reassembly.
fn midway(medium: Medium) -> (World, Handles) {
    let (mut at_a, mut at_b) = (Port::new(medium), Port::new(medium));
    let (a, b) = (host(&mut at_a, 1), host(&mut at_b, 2));
    let mut world = World {
        a,
        b,
        at_a,
        at_b,
        now: 0,
    };
    let mut seen = Seen::default();
    let mut listener = world.b.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    let to_b = |port| Endpoint::new(Address::V4([10, 0, 0, 2]), port);
    let client = world
        .a
        .connect(to_b(80), LocalPort::Any, TCP, TcpOptions::new())
        .unwrap();
    let ua = world.a.bind_udp(5000, UDP, UdpOptions::new()).unwrap();
    let ub = world.b.bind_udp(5001, UDP, UdpOptions::new()).unwrap();
    for _ in 0..200 {
        world.turn(&mut seen, &mut |_, _| false);
        world.now += 10;
    }
    let server = world.b.accept(&mut listener).unwrap().unwrap();
    let h = Handles {
        client,
        server,
        ua,
        ub,
    };

    world
        .a
        .udp_mut(&h.ua)
        .send_to(b"waiting", to_b(5001))
        .unwrap();
    let data = stream();
    assert_eq!(world.a.tcp_mut(&h.client).send(&data).unwrap(), data.len());
    // The second full segment is lost; so are the server's answers.
    let mut full = 0;
    world.turn(&mut seen, &mut |_, frame| {
        full += usize::from(frame.len() > 1400);
        full == 2 && frame.len() > 1400
    });
    assert!(full > 2, "a segment after the lost one: {full}");
    world
        .at_b
        .rx
        .push_back(fragment(medium, &udp(&[9; 1000]), 0, 512));
    world.turn(&mut seen, &mut |from, _| from == 'b');
    world
        .a
        .udp_mut(&h.ua)
        .send_to(b"first", to_b(5001))
        .unwrap();
    world
        .a
        .udp_mut(&h.ua)
        .send_to(b"second", to_b(5001))
        .unwrap();

    assert!(world.a.tcp(&h.client).status().unwrap().send_queue > 0);
    assert!(world.b.udp(&h.ub).peek().is_ok());
    (world, h)
}

/// The rest of the datagram in reassembly.
fn tail(medium: Medium) -> Vec<u8> {
    fragment(medium, &udp(&[9; 1000]), 512, 1008)
}

fn same_from_the_same_input(medium: Medium) {
    let (mut world, h) = midway(medium);
    let mut copy = world.clone();
    let first = world.finish(&h, &tail(medium), b"answer");
    let second = copy.finish(&h, &tail(medium), b"answer");
    assert_eq!(first, second);
    // The conversation did go on: everything lost, held and queued arrived.
    assert_eq!(first.at_server, stream());
    assert_eq!(first.at_client, b"answer");
    for datagram in [&b"waiting"[..], b"first", b"second", &[9; 1000]] {
        assert!(first.datagrams.iter().any(|d| d == datagram));
    }
}

#[test]
fn a_copy_sends_the_same_frames_from_the_same_input() {
    same_from_the_same_input(Medium::Ip);
    same_from_the_same_input(Medium::Ethernet);
}

fn neither_changes_the_other(medium: Medium) {
    let (world, h) = midway(medium);
    let (mut alone, mut kept, mut other) = (world.clone(), world.clone(), world);
    let expected = alone.finish(&h, &tail(medium), b"answer");

    // The other copy gets another end of the datagram and another answer,
    // and its client closes; the kept copy runs after all of it.
    let mut another = udp(&[9; 1000]);
    another[512..].fill(4);
    let differs = other.finish(&h, &fragment(medium, &another, 512, 1008), b"no");
    assert_eq!(differs.at_client, b"no");
    assert!(differs.datagrams.iter().any(|d| d.ends_with(&[4; 496])));
    other.a.tcp_mut(&h.client).shutdown().unwrap();
    let mut after = Seen::default();
    other.turn(&mut after, &mut |_, _| false);
    assert!(!after.frames.is_empty(), "the client's FIN");

    assert_eq!(kept.finish(&h, &tail(medium), b"answer"), expected);
    // The handles still name the kept copy's sockets.
    kept.b.close(h.ub).unwrap();
    kept.a.abort(h.client).unwrap();
}

#[test]
fn neither_copy_changes_the_other() {
    neither_changes_the_other(Medium::Ip);
    neither_changes_the_other(Medium::Ethernet);
}

/// Both copies hold the same randomness state: the same port and initial
/// sequence number for the next connection, and the same times and nonces
/// for the next neighbour discovery.
#[test]
fn both_copies_draw_the_same_random_values() {
    let (world, _) = midway(Medium::Ethernet);
    let run = |mut world: World| {
        let mut seen = Seen::default();
        let address = Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 9));
        world
            .a
            .set_ip_addrs(&[
                Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap(),
                Cidr::new(address, 64).unwrap(),
            ])
            .unwrap();
        let to = Endpoint::new(Address::V4([10, 0, 0, 2]), 81);
        let _second = world
            .a
            .connect(to, LocalPort::Any, TCP, TcpOptions::new())
            .unwrap();
        for _ in 0..200 {
            world.turn(&mut seen, &mut |_, _| false);
            world.now += 50;
        }
        seen
    };
    assert_eq!(run(world.clone()), run(world));
}

/// A copied handle names the same socket. Once that socket is closed, the
/// copy is refused, and again when new sockets hold every row: it never
/// reaches the next socket of its row.
#[test]
fn a_copied_udp_handle_is_refused_once_its_socket_is_closed() {
    let (mut world, h) = midway(Medium::Ip);
    let copy = h.ub.clone();
    assert!(world.b.udp(&copy).peek().is_ok());
    world.b.close(h.ub).unwrap();
    let to = Endpoint::new(Address::V4([10, 0, 0, 1]), 5000);
    let refused = |world: &mut World| {
        let gone = InvalidHandle;
        assert_eq!(world.b.udp(&copy).status().err(), Some(gone));
        assert_eq!(
            world.b.udp_mut(&copy).send_to(b"x", to),
            Err(UdpSendError::InvalidHandle)
        );
        assert_eq!(world.b.close(copy.clone()).unwrap_err().error(), gone);
    };
    refused(&mut world);

    // Both of the network's UDP rows, so the closed socket's too.
    let next = [5001, 5002].map(|port| world.b.bind_udp(port, UDP, UdpOptions::new()).unwrap());
    refused(&mut world);
    for (socket, port) in next.iter().zip([5001, 5002]) {
        let status = world.b.udp(socket).status().unwrap();
        assert_eq!((status.endpoint.port, status.can_recv), (port, false));
    }
}

#[test]
fn a_copied_tcp_handle_is_refused_once_its_connection_is_closed() {
    let (mut world, h) = midway(Medium::Ip);
    let copy = h.client.clone();
    assert_eq!(
        world.a.tcp(&copy).status().unwrap().state,
        State::Established
    );
    world.a.close(h.client).unwrap();
    world.b.close(h.server).unwrap();
    let refused = |world: &mut World| {
        let gone = InvalidHandle;
        assert_eq!(world.a.tcp(&copy).status().err(), Some(gone));
        assert_eq!(
            world.a.tcp_mut(&copy).send(b"x"),
            Err(SendError::InvalidHandle)
        );
        assert_eq!(world.a.close(copy.clone()).unwrap_err().error(), gone);
        assert_eq!(world.a.abort(copy.clone()).unwrap_err().error(), gone);
    };
    refused(&mut world);

    // Five minutes, for the connection to close and its row to be free.
    let mut seen = Seen::default();
    for _ in 0..300 {
        world.turn(&mut seen, &mut |_, _| false);
        world.now += 1000;
    }
    // All three of the network's TCP rows, so the closed connection's too.
    let to = Endpoint::new(Address::V4([10, 0, 0, 2]), 81);
    let next = [(); 3].map(|()| {
        world
            .a
            .connect(to, LocalPort::Any, TCP, TcpOptions::new())
            .unwrap()
    });
    refused(&mut world);
    for stream in &next {
        let status = world.a.tcp(stream).status().unwrap();
        assert_eq!((status.state, status.send_queue), (State::SynSent, 0));
    }
}

#[test]
fn a_copied_listener_is_refused_once_it_is_closed() {
    let (mut world, _) = midway(Medium::Ip);
    // `a` has two rows free.
    let mut listener = world.a.listen(90, 1, TCP, TcpOptions::new()).unwrap();
    let mut copy = listener.clone();
    assert!(world.a.accept(&mut listener).unwrap().is_none());
    world.a.close(listener).unwrap();
    assert_eq!(
        world.a.accept(&mut copy).unwrap_err(),
        AcceptError::InvalidHandle
    );

    let mut next = [91, 92].map(|port| world.a.listen(port, 1, TCP, TcpOptions::new()).unwrap());
    assert_eq!(
        world.a.accept(&mut copy).unwrap_err(),
        AcceptError::InvalidHandle
    );
    assert_eq!(world.a.close(copy).unwrap_err().error(), InvalidHandle);
    for listener in &mut next {
        assert!(world.a.accept(listener).unwrap().is_none());
    }
}

/// Pins down what the docs of `TcpListener` and of a network's copy warn of:
/// two clones of one listener used on the same network both accept the same
/// connection.
#[test]
fn two_clones_of_a_listener_accept_the_same_connection() {
    let (mut world, _) = midway(Medium::Ip);
    let mut listener = world.b.listen(90, 1, TCP, TcpOptions::new()).unwrap();
    let mut copy = listener.clone();
    let to = Endpoint::new(Address::V4([10, 0, 0, 2]), 90);
    let _client = world
        .a
        .connect(to, LocalPort::Any, TCP, TcpOptions::new())
        .unwrap();
    for _ in 0..200 {
        world.turn(&mut Seen::default(), &mut |_, _| false);
        world.now += 10;
    }
    let first = world.b.accept(&mut listener).unwrap().unwrap();
    let second = world.b.accept(&mut copy).unwrap().unwrap();
    assert_eq!(first, second);
    // One connection: closed through one handle, it is gone for the other.
    world.b.close(first).unwrap();
    assert_eq!(world.b.tcp(&second).status().err(), Some(InvalidHandle));
}

/// Each of two copies of a network closes the same connection with its own
/// handle: the first close leaves the other copy's connection open, and both
/// connections end the same way.
#[test]
fn each_copy_closes_the_connection_with_its_own_handle() {
    let (mut world, h) = midway(Medium::Ip);
    let (mut copy, others) = (world.clone(), h.clone());
    let close = |world: &mut World, h: &Handles| {
        world.a.close(h.client.clone()).unwrap();
        assert_eq!(world.a.tcp(&h.client).status().err(), Some(InvalidHandle));
        let seen = world.finish(h, &tail(Medium::Ip), b"");
        assert_eq!(seen.at_server, stream());
        assert_eq!(
            world.b.tcp_mut(&h.server).recv(&mut [0; 1]),
            Err(RecvError::Finished)
        );
        seen
    };
    let first = close(&mut world, &h);
    assert_eq!(
        copy.a.tcp(&others.client).status().unwrap().state,
        State::Established
    );
    assert_eq!(close(&mut copy, &others), first);
}
