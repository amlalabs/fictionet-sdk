//! A socket set moved, with a connection open, to an interface whose device
//! carries smaller packets.

use fictionet_block::{Block, Boxed};
use std::alloc::Global;
use std::collections::VecDeque;

use fictionet_core::{Address, Cidr, DadSource, Endpoint, Ipv4IdKey, NdSource, PortSource};
use fictionet_layer_link::Sources;
use fictionet_layer_tcp::{Conn, EARLY_RUNS, NO_RESET, Owed, RESETS, Run, Tcp, runs_for};
use fictionet_layer_udp::{self as udp, Addresses, Bootstrap, Meta, Udp};
use fictionet_stack::device::{Device, DeviceCapabilities, Medium};
use fictionet_stack::iface::InterfaceOf;
use fictionet_stack::sockets::{
    SocketSet, TcpBuffers, TcpEntry, TcpHandle, TcpMemory, UdpEntry, UdpMemory,
};
use fictionet_stack::time::Instant;

const TCP: TcpBuffers = TcpBuffers::new()
    .receive_bytes(BUFFER)
    .send_bytes(BUFFER)
    .early_runs(8);

/// The arenas of a host's link with places for eight IPv4 and eight IPv6
/// neighbours and 32 notices.
fn host_arenas() -> fictionet_layer_link::Arenas<fictionet_layer_link::OwnedLink<Global>> {
    fictionet_layer_link::Arenas::on(
        Block::repeat(fictionet_layer_link::NO_NEIGHBOUR, 8, Global).unwrap(),
        Block::repeat(fictionet_layer_link::nd::NO_NEIGHBOUR6, 8, Global).unwrap(),
        Block::repeat(fictionet_layer_link::NOTHING_UP, 32, Global).unwrap(),
        Boxed::new(
            [fictionet_layer_link::nd::NO_OWN; fictionet_layer_link::nd::ADDRESSES6],
            Global,
        )
        .unwrap(),
        Boxed::new(
            [fictionet_layer_link::nd::NO_DEST6; fictionet_layer_link::nd::DESTS6],
            Global,
        )
        .unwrap(),
        Boxed::new(
            [fictionet_layer_link::NOTHING_OWED; fictionet_layer_link::OWED],
            Global,
        )
        .unwrap(),
    )
}

/// IP's memory for packets of up to `mtu` octets and for `messages` ICMP
/// messages.
fn ip_arenas(
    mtu: usize,
    messages: usize,
) -> fictionet_layer_ip::Arenas<fictionet_layer_ip::OwnedIp<Global>> {
    fictionet_layer_ip::Arenas::on(
        Block::repeat(0, fictionet_stack::reassembly_arena(mtu), Global).unwrap(),
        Block::repeat(fictionet_layer_ip::NO_MESSAGE, messages, Global).unwrap(),
        Block::repeat(0, fictionet_stack::message_arena(mtu, messages), Global).unwrap(),
        Boxed::new(
            [fictionet_layer_ip::FREE; fictionet_layer_ip::SLOTS],
            Global,
        )
        .unwrap(),
        Boxed::new(
            [fictionet_layer_ip::NO_ROUTE4; fictionet_layer_ip::ROUTES],
            Global,
        )
        .unwrap(),
        Boxed::new(
            [fictionet_layer_ip::NO_ROUTE6; fictionet_layer_ip::ROUTES],
            Global,
        )
        .unwrap(),
        Boxed::new(
            [fictionet_layer_ip::NO_PMTU4; fictionet_layer_ip::PMTU4_SLOTS],
            Global,
        )
        .unwrap(),
        Boxed::new(
            [fictionet_layer_ip::NO_PMTU6; fictionet_layer_ip::PMTU6_SLOTS],
            Global,
        )
        .unwrap(),
    )
}

/// The device MTU the connection opens at.
const LARGE: usize = 9000;
const BUFFER: usize = 32768;
/// The octets of text sent after the move.
const TEXT: usize = 20000;

type Interface =
    InterfaceOf<fictionet_layer_link::OwnedLink<Global>, fictionet_layer_ip::OwnedIp<Global>>;
type Sockets = SocketSet<Streams, Datagrams>;

struct Streams;

impl fictionet_layer_tcp::Memory for Streams {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

impl TcpMemory for Streams {
    type Entries = Vec<TcpEntry>;
}

struct Datagrams;

impl udp::Memory for Datagrams {
    type Meta = Vec<Meta>;
    type Payload = Vec<u8>;
    type Rows = Vec<udp::Socket<Vec<Meta>, Vec<u8>>>;
    type Addresses = Addresses;
    const BOOTSTRAP: Bootstrap = Bootstrap::Off;
}

impl UdpMemory for Datagrams {
    type Entries = Vec<UdpEntry>;

    fn set_addresses(held: &mut Addresses, addresses: Addresses) {
        *held = addresses;
    }
}

/// A device that carries bare IP packets of up to `mtu` octets.
struct Packets {
    mtu: usize,
    received: VecDeque<Vec<u8>>,
    sent: VecDeque<Vec<u8>>,
    filling: Vec<u8>,
}

impl Packets {
    const fn new(mtu: usize) -> Self {
        Self {
            mtu,
            received: VecDeque::new(),
            sent: VecDeque::new(),
            filling: Vec::new(),
        }
    }
}

impl Device for Packets {
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: self.mtu,
            loopback: false,
        }
    }

    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.received.front().map(Vec::as_slice)
    }

    fn release(&mut self) {
        self.received.pop_front();
    }

    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.filling = vec![0; len];
        Some(&mut self.filling)
    }

    fn send(&mut self) {
        self.sent.push_back(core::mem::take(&mut self.filling));
    }
}

const fn address(last: u8) -> Address {
    Address::V4([10, 0, 0, last])
}

/// An interface on `device` that gives `sockets` the address `10.0.0.<last>/24`.
fn interface(last: u8, device: &mut Packets, sockets: &mut Sockets) -> Interface {
    let sources = Sources {
        nd: NdSource::new([last; 32]),
        dad: DadSource::new([last; 32]),
    };
    let ports = PortSource::new([last; 32]);
    let ids = Ipv4IdKey::new([last; 32]);
    let mut made = Interface::new(
        host_arenas(),
        ip_arenas(LARGE, 8),
        None,
        sources,
        ports,
        ids,
        LARGE,
        device,
        Instant::from_millis(0),
    )
    .expect("the device is one the stack takes");
    let given = [Cidr::new(address(last), 24).unwrap()];
    assert!(made.set_ip_addrs(&given, sockets));
    made
}

/// A set with one TCP socket, and its handle.
fn sockets(id: u8) -> (Sockets, TcpHandle) {
    let config = fictionet_layer_tcp::Config {
        connections: 1,
        resets: RESETS,
    };
    let row = Conn::closed(
        vec![0; BUFFER],
        vec![0; BUFFER],
        vec![Run::EMPTY; EARLY_RUNS],
        vec![Run::EMPTY; runs_for(BUFFER)],
    );
    let arenas = fictionet_layer_tcp::Arenas {
        rows: vec![row],
        owed: vec![NO_RESET; RESETS],
    };
    let tcp = Tcp::new(&config, arenas, [id; 32]).expect("the TCP arenas fit");
    let udp_config = udp::Config { sockets: 0 };
    let none = udp::Arenas {
        rows: Vec::new(),
        addresses: Addresses::NONE,
    };
    let udp = Udp::new(&udp_config, &udp::HostConfig::ZERO, none).expect("the UDP arenas fit");
    let tcp = (tcp, vec![TcpEntry::EMPTY]);
    let Ok(mut set) = Sockets::new(u32::from(id), tcp, (udp, Vec::new())) else {
        panic!("one entry for each row");
    };
    let socket = set.add_tcp(&TCP).expect("the row is free");
    (set, socket)
}

/// One end of the connection: its interface, device and sockets.
struct Host {
    interface: Interface,
    device: Packets,
    sockets: Sockets,
    socket: TcpHandle,
}

impl Host {
    fn new(last: u8) -> Self {
        let mut device = Packets::new(LARGE);
        let (mut sockets, socket) = sockets(last);
        let interface = interface(last, &mut device, &mut sockets);
        Self {
            interface,
            device,
            sockets,
            socket,
        }
    }

    /// Polls at `now` and hands `peer` what was sent. The longest packet.
    fn poll(&mut self, now: i64, peer: &mut Self) -> usize {
        self.interface.poll(
            Instant::from_millis(now),
            &mut self.device,
            &mut self.sockets,
        );
        let longest = self.device.sent.iter().map(Vec::len).max();
        peer.device.received.append(&mut self.device.sent);
        longest.unwrap_or(0)
    }

    /// Reads every ready octet away.
    fn read(&mut self) -> usize {
        let mut out = vec![0; BUFFER];
        let read = self.sockets.tcp_mut().recv_slice(self.socket, &mut out);
        read.unwrap_or(0)
    }
}

/// RFC 9293 section 3.7.1 (MUST-16): a segment is no longer than "the
/// largest transmission size permitted by the IP layer". A connection opened
/// at a device MTU of 9000 goes on over a device of 80 octets.
#[test]
fn an_open_connection_goes_on_over_a_device_of_eighty_octets() {
    let (mut a, mut b) = (Host::new(1), Host::new(2));
    let listening = b.sockets.tcp_mut().listen(b.socket, 80.into());
    assert_eq!(listening, Ok(()));
    let remote = Endpoint {
        address: address(2),
        port: 80,
    };
    let connecting = a
        .sockets
        .tcp_mut()
        .connect(a.socket, &mut a.interface, remote, 0.into());
    assert_eq!(connecting, Ok(()));
    for now in 1..10 {
        a.poll(now, &mut b);
        b.poll(now, &mut a);
    }

    a.device = Packets::new(80);
    a.interface = interface(1, &mut a.device, &mut a.sockets);
    let taken = a.sockets.tcp_mut().send_slice(a.socket, &vec![7; TEXT]);
    assert_eq!(taken, Ok(TEXT));
    let (mut longest, mut read) = (0, 0);
    for now in 10..1000 {
        longest = longest.max(a.poll(now, &mut b));
        b.poll(now, &mut a);
        read += b.read();
    }
    assert_eq!((longest, read), (80, TEXT));
}
