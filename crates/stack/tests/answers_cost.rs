//! What a poll that sends IP's own answers reads of the messages IP owes. It
//! looks through them once, not before each frame, so twice the answers cost
//! about twice the reads. The reads are the calls for the storage.
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "a test fails by panicking"
)]

use std::alloc::Global;
use std::cell::Cell;
use std::rc::Rc;

use fictionet_block::{Block, Boxed};
use fictionet_core::{Address, Cidr, DadSource, Ipv4IdKey, NdSource, PortSource, Time};
use fictionet_layer_ip::{Arenas, Memory, Message, NO_MESSAGE, OwnedIp, SLOTS};
use fictionet_layer_tcp::{
    Arenas as TcpArenas, Config as TcpConfig, Conn, NO_RESET, Owed, Run, Tcp,
};
use fictionet_layer_udp::{
    Addresses, Arenas as UdpArenas, Bootstrap, Config as UdpConfig, HostConfig, Meta, Socket, Udp,
};
use fictionet_stack::device::{Device, DeviceCapabilities, Medium};
use fictionet_stack::iface::InterfaceOf;
use fictionet_stack::sockets::{SocketSet, TcpEntry, TcpMemory, UdpEntry, UdpMemory};

/// Storage that counts the calls for it.
struct Counted<T>(Vec<T>, Rc<Cell<usize>>);

impl<T> AsRef<[T]> for Counted<T> {
    fn as_ref(&self) -> &[T] {
        self.1.set(self.1.get() + 1);
        &self.0
    }
}

impl<T> AsMut<[T]> for Counted<T> {
    fn as_mut(&mut self) -> &mut [T] {
        self.1.set(self.1.get() + 1);
        &mut self.0
    }
}

/// IP's memory in a heap, but for the table of the messages owed.
struct Counting;

type Heap = OwnedIp<Global>;

impl Memory for Counting {
    type Addresses4 = <Heap as Memory>::Addresses4;
    type Addresses6 = <Heap as Memory>::Addresses6;
    type Routes4 = <Heap as Memory>::Routes4;
    type Routes6 = <Heap as Memory>::Routes6;
    type Slots = <Heap as Memory>::Slots;
    type Reassembly = <Heap as Memory>::Reassembly;
    type Messages = Counted<Message>;
    type MessageBytes = <Heap as Memory>::MessageBytes;
    type PathMtu4 = <Heap as Memory>::PathMtu4;
    type PathMtu6 = <Heap as Memory>::PathMtu6;
}

/// The memory of a host with no sockets.
struct NoSockets;

impl fictionet_layer_tcp::Memory for NoSockets {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

impl TcpMemory for NoSockets {
    type Entries = Vec<TcpEntry>;
}

impl fictionet_layer_udp::Memory for NoSockets {
    type Meta = Vec<Meta>;
    type Payload = Vec<u8>;
    type Rows = Vec<Socket<Vec<Meta>, Vec<u8>>>;
    type Addresses = Addresses;
    const BOOTSTRAP: Bootstrap = Bootstrap::Off;
}

impl UdpMemory for NoSockets {
    type Entries = Vec<UdpEntry>;
    fn set_addresses(held: &mut Addresses, addresses: Addresses) {
        *held = addresses;
    }
}

fn no_sockets() -> SocketSet<NoSockets, NoSockets> {
    let tcp = Tcp::new(
        &TcpConfig {
            connections: 0,
            resets: 1,
        },
        TcpArenas {
            rows: Vec::new(),
            owed: vec![NO_RESET],
        },
        [7; 32],
    );
    let udp = Udp::new(
        &UdpConfig { sockets: 0 },
        &HostConfig::ZERO,
        UdpArenas {
            rows: Vec::new(),
            addresses: Addresses::NONE,
        },
    );
    SocketSet::new(1, (tcp.unwrap(), Vec::new()), (udp.unwrap(), Vec::new())).unwrap()
}

/// A device that brings `requests` Echo Requests and takes frames when `open`.
struct Wire {
    requests: usize,
    open: bool,
    frame: Vec<u8>,
    sent: usize,
}

/// An Echo Request from 10.0.0.2 to 10.0.0.1.
const REQUEST: [u8; 28] = [
    0x45, 0, 0, 28, 0, 0, 0x40, 0, 64, 1, 0x26, 0xdf, 10, 0, 0, 2, 10, 0, 0, 1, 8, 0, 0xf7, 0xfd,
    0, 1, 0, 1,
];

impl Device for Wire {
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            loopback: false,
        }
    }
    fn receive(&mut self, _: Time) -> Option<&[u8]> {
        self.requests = self.requests.checked_sub(1)?;
        Some(&REQUEST)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Time, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        self.open.then_some(&mut self.frame[..])
    }
    fn send(&mut self) {
        self.sent += 1;
    }
}

/// IP's memory for `answers` replies; `count` counts the calls for the table.
fn ip_arenas(answers: usize, count: Rc<Cell<usize>>) -> Arenas<Counting> {
    // The places past those of the replies are for the reassemblies.
    let places = answers + SLOTS;
    let heap = Arenas::<Heap>::on(
        Block::repeat(0, fictionet_stack::reassembly_arena(1500), Global).unwrap(),
        Block::repeat(NO_MESSAGE, 0, Global).unwrap(),
        Block::repeat(0, fictionet_stack::message_arena(1500, places), Global).unwrap(),
        Boxed::new([fictionet_layer_ip::FREE; SLOTS], Global).unwrap(),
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
    );
    Arenas {
        addresses4: heap.addresses4,
        addresses6: heap.addresses6,
        routes4: heap.routes4,
        routes6: heap.routes6,
        slots: heap.slots,
        reassembly: heap.reassembly,
        messages: Counted(vec![NO_MESSAGE; places], count),
        message_bytes: heap.message_bytes,
        path_mtu4: heap.path_mtu4,
        path_mtu6: heap.path_mtu6,
    }
}

fn link_arenas() -> fictionet_layer_link::Arenas<fictionet_layer_link::OwnedLink<Global>> {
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

/// How often the poll that sends `answers` Echo Replies asks for the table.
fn reads(answers: usize) -> usize {
    let mut wire = Wire {
        requests: 0,
        open: false,
        frame: Vec::new(),
        sent: 0,
    };
    let count = Rc::new(Cell::new(0));
    let mut iface = InterfaceOf::<fictionet_layer_link::OwnedLink<Global>, Counting>::new(
        link_arenas(),
        ip_arenas(answers, Rc::clone(&count)),
        None,
        fictionet_layer_link::Sources {
            nd: NdSource::new([1; 32]),
            dad: DadSource::new([2; 32]),
        },
        PortSource::new([3; 32]),
        Ipv4IdKey::new([4; 32]),
        1500,
        &mut wire,
        Time::from_millis(0),
    )
    .unwrap();
    let mut sockets = no_sockets();
    let host = Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap();
    assert!(iface.set_ip_addrs(&[host], &mut sockets));
    wire.requests = answers;
    while wire.requests > 0 {
        iface.poll(Time::from_millis(1), &mut wire, &mut sockets);
    }
    wire.open = true;
    count.set(0);
    iface.poll(Time::from_millis(2), &mut wire, &mut sockets);
    assert_eq!(wire.sent, answers);
    count.get()
}

#[test]
fn a_poll_looks_through_the_messages_it_owes_once() {
    let [some, twice] = [32, 64].map(reads);
    assert!(twice < 3 * some, "{some} reads, then {twice}");
}
