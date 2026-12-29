//! The entries: a row whose generation is spent is never named again, a
//! removed socket's handle names nothing, a room ends with the poll
//! after it for good, and a taken list of addresses brings what TCP owes.

use fictionet_core::{Address, Cidr, DadSource, Endpoint, NdSource, PortSource};
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall};
use fictionet_layer_link::OwnedLink;
use fictionet_layer_tcp::{Arenas, Config, Conn, NO_RESET, Owed, Run, Tcp};
use fictionet_layer_udp::{
    Addresses, Bootstrap, HostConfig, MIN_RECEIVE_BUFFER, Meta, Queue, Socket, SourceCheck, Udp,
};
use std::alloc::Global;

use super::tcp::SendError;
use super::{
    BindError, Capacities, Full, InvalidHandle, ListenEndpoint, SocketSet, TcpEntry, TcpHandle,
    TcpMemory, TcpSockets, UdpEntry, UdpMemory,
};
use crate::device::{Device, DeviceCapabilities, Medium};
use crate::iface::InterfaceOf;
use crate::time::Instant;

struct Rows<const N: usize>;

impl<const N: usize> fictionet_layer_tcp::Memory for Rows<N> {
    type Buffer = [u8; 64];
    type Runs = [Run; 8];
    type Rows = [Conn<[u8; 64], [Run; 8]>; N];
    type Owed = [Owed; 1];
}

impl<const N: usize> TcpMemory for Rows<N> {
    type Entries = [TcpEntry; N];
}

struct UdpRows<const N: usize>;

impl<const N: usize> fictionet_layer_udp::Memory for UdpRows<N> {
    type Meta = [Meta; 1];
    type Payload = [u8; MIN_RECEIVE_BUFFER];
    type Rows = [Socket<[Meta; 1], [u8; MIN_RECEIVE_BUFFER]>; N];
    type Addresses = Addresses;
    const BOOTSTRAP: Bootstrap = Bootstrap::Off;
}

impl<const N: usize> UdpMemory for UdpRows<N> {
    type Entries = [UdpEntry; N];

    fn set_addresses(held: &mut Addresses, addresses: Addresses) {
        *held = addresses;
    }
}

fn host<const N: usize>() -> Tcp<Rows<N>> {
    let config = Config {
        connections: N,
        receive_bytes: 64,
        send_bytes: 64,
        runs: 8,
        early_runs: 8,
        resets: 1,
    };
    let row = |_| {
        Conn::closed_with_flight(
            [0; 64],
            [0; 64],
            [Run::EMPTY; 8],
            [Run::EMPTY; 8],
            [Run::EMPTY; 8],
        )
    };
    let arenas = Arenas {
        rows: core::array::from_fn(row),
        owed: [NO_RESET],
    };
    Tcp::new(&config, arenas, [1; 32]).expect("the arenas fit")
}

fn table() -> TcpSockets<Rows<1>> {
    let mut t = TcpSockets::new(7, host(), [TcpEntry::EMPTY], 64, 64);
    assert!(t.entries_match());
    t
}

fn set<const T: usize, const U: usize>() -> SocketSet<Rows<T>, UdpRows<U>> {
    let config = fictionet_layer_udp::Config {
        sockets: U,
        entries: 1,
        payload_bytes: MIN_RECEIVE_BUFFER,
    };
    let arenas = fictionet_layer_udp::Arenas {
        rows: core::array::from_fn(|_| {
            let queue = || Queue::new([Meta::EMPTY; 1], [0; MIN_RECEIVE_BUFFER]);
            Socket {
                port: 0,
                waiting: 0,
                address: None,
                checked4: SourceCheck::Unchecked,
                checked6: SourceCheck::Unchecked,
                remote: None,
                bootstrap: Bootstrap::Off,
                rx: queue(),
                tx: queue(),
            }
        }),
        addresses: Addresses::NONE,
    };
    let udp = Udp::new(&config, &HostConfig::ZERO, arenas).expect("the arenas fit");
    let capacities = Capacities {
        tcp_receive: 64,
        tcp_send: 64,
        udp_entries: 1,
        udp_payload: MIN_RECEIVE_BUFFER,
    };
    let tcp = (host(), [TcpEntry::EMPTY; T]);
    SocketSet::new(7, tcp, (udp, [UdpEntry::EMPTY; U]), capacities).expect("a set")
}

/// A set of two TCP sockets, each with a connection asked for.
fn two_opening() -> (SocketSet<Rows<2>, UdpRows<0>>, [TcpHandle; 2]) {
    let mut set = set();
    let sockets = [5001, 5002].map(|local_port| {
        let h = set.tcp.add().expect("a free row");
        let row = set.tcp.row_of(h).expect("a live socket");
        let open = TcpHostCall::OpenActive {
            row,
            local_address: Address::v4(0x0a00_0001),
            local_port,
            remote_address: Address::v4(0x0a00_0002),
            remote_port: 80,
        };
        let TcpHostAnswer::Named(name) = set.tcp.host.host_call(0, open) else {
            panic!("the OPEN is refused");
        };
        set.tcp.finish_open(row, name, ListenEndpoint::default());
        h
    });
    (set, sockets)
}

#[test]
fn a_spent_generation_is_never_named_again() {
    let mut t = table();
    t.entries[0].generation = u32::MAX - 1;
    let last = t.add().expect("one generation is left");
    t.remove(0);
    assert_eq!(t.add(), Err(Full), "the row is spent");
    assert_eq!(t.row_of(last), Err(InvalidHandle));
}

#[test]
fn a_removed_handle_names_nothing_and_the_row_is_named_anew() {
    let mut t = table();
    let first = t.add().expect("a free row");
    t.remove(0);
    let second = t.add().expect("the row settled at once");
    assert_ne!(first, second);
    assert_eq!(t.row_of(first), Err(InvalidHandle));
    assert_eq!(t.row_of(second), Ok(0));
}

/// The count of polls that ended a room comes back to an old room's after
/// 2^64 of them. The test writes the count; no run makes so many polls.
#[test]
fn an_old_room_stays_over_when_the_count_of_polls_comes_back() {
    let (mut set, [old, other]) = two_opening();
    let given = set.tcp.epoch;
    let room = set.tcp.send_room(old).expect("room").len();
    set.finish_poll(1);
    set.tcp.epoch = given.wrapping_sub(1);
    set.tcp.send_room(other).expect("room");
    set.finish_poll(2);
    assert_eq!(set.tcp.epoch, given, "the count came back");
    let new = set.tcp.send_room(other).expect("room").len();
    assert_eq!(
        set.tcp.send_written(old, room),
        Err(SendError::InvalidCount)
    );
    assert_eq!(set.tcp.send_written(other, new), Ok(()));
}

/// A device on bare IP that brings nothing and takes nothing.
struct Wire;

impl Device for Wire {
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            loopback: false,
        }
    }
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        None
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, _: usize) -> Option<&mut [u8]> {
        None
    }
    fn send(&mut self) {}
}

const REASSEMBLY: usize = crate::reassembly_arena(1500);
const MESSAGES: usize = crate::message_arena(1500, 16);

/// An interface on that device, with the address `address`.
fn interface(
    address: Address,
    prefix_len: u8,
) -> InterfaceOf<OwnedLink<Global>, REASSEMBLY, MESSAGES> {
    let sources = fictionet_layer_link::Sources {
        nd: NdSource::new([1; 32]),
        dad: DadSource::new([2; 32]),
    };
    let mut iface = InterfaceOf::new(
        crate::host_arenas(),
        None,
        sources,
        PortSource::new([3; 32]),
        fictionet_core::Ipv4IdKey::new([4; 32]),
        &mut Wire,
        Instant::from_millis(7),
    )
    .expect("the MTU fits");
    let own = Cidr::new(address, prefix_len).unwrap();
    assert!(iface.set_ip_addrs(&[own], &mut set::<1, 0>()));
    iface
}

/// The count of the interface's changes comes back to the one the sockets
/// copied after 2^63 of them. The test writes the count; no run makes so many
/// changes.
#[test]
fn a_bind_reads_the_addresses_when_the_count_of_changes_comes_back() {
    let mut set = set::<1, 1>();
    let address = Address::v4(0x0a00_0001);
    let iface = interface(address, 24);
    set.config_gen = iface.stack.config_gen();
    let h = set.add_udp().expect("a free row");
    let local = ListenEndpoint {
        address: Some(address),
        port: 53,
    };
    assert_eq!(iface.bind_udp(&mut set, h, local), Ok(()));
}

/// IP gives up an IPv6 address when the link finds another host at it, which
/// a frame may tell in the middle of a poll. A bind to it is refused at once,
/// before the next poll copies IP's addresses.
#[test]
fn a_bind_reads_the_addresses_ip_holds() {
    let mut set = set::<1, 1>();
    let address = Address::v6(0xfd00 << 112 | 1);
    let mut iface = interface(address, 64);
    let h = set.add_udp().expect("a free row");
    let local = ListenEndpoint {
        address: Some(address),
        port: 53,
    };
    iface.poll(Instant::from_millis(8), &mut Wire, &mut set);
    assert!(iface.stack.holds_source(&address));
    iface.stack.ip.configure6(8, &[], 0);
    assert!(!iface.stack.holds_source(&address));
    assert_eq!(iface.bind_udp(&mut set, h, local), Err(BindError::NotLocal));
}

/// A CLOSE in SYN-SENT with text queued owes the user the report "Closing" (RFC 9293 section 3.10.4). A list of
/// addresses that is taken pulls up what the layers owe, as a poll does, and so brings that report.
#[test]
fn a_list_of_addresses_brings_the_report_of_a_close() {
    let mut set = set::<1, 0>();
    let address = Address::v4(0x0a00_0001);
    let mut iface = interface(address, 24);
    let h = set.tcp.add().expect("a free row");
    let remote = Endpoint {
        address: Address::v4(0x0a00_0002),
        port: 80,
    };
    let dial = set
        .tcp
        .connect(h, &mut iface, remote, ListenEndpoint::default());
    assert_eq!(dial, Ok(()));
    iface.poll(Instant::from_millis(8), &mut Wire, &mut set);
    assert_eq!(set.tcp.send_slice(h, b"text"), Ok(4));
    assert_eq!(set.tcp.close(h), Ok(()));
    assert!(!set.tcp.reported);
    let own = Cidr::new(address, 24).unwrap();
    assert!(iface.set_ip_addrs(&[own], &mut set));
    assert!(set.tcp.reported);
}
