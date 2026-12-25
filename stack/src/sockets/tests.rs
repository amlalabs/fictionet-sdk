//! The entries: a row whose generation is spent is never named again, a
//! removed socket's handle names nothing, and a room ends with the poll
//! after it for good.

use fictionet_core::Address;
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall};
use fictionet_layer_tcp::{Arenas, Config, Conn, NO_RESET, Owed, Run, Tcp};
use fictionet_layer_udp::{
    Addresses, Bootstrap, HostConfig, MIN_RECEIVE_BUFFER, Meta, Socket, Udp,
};

use super::tcp::SendError;
use super::{
    Capacities, Full, InvalidHandle, ListenEndpoint, SocketSet, TcpEntry, TcpHandle, TcpMemory,
    TcpSockets, UdpEntry, UdpMemory,
};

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

struct NoUdp;

impl fictionet_layer_udp::Memory for NoUdp {
    type Meta = [Meta; 1];
    type Payload = [u8; MIN_RECEIVE_BUFFER];
    type Rows = [Socket<[Meta; 1], [u8; MIN_RECEIVE_BUFFER]>; 0];
    type Addresses = Addresses;
    const BOOTSTRAP: Bootstrap = Bootstrap::Off;
}

impl UdpMemory for NoUdp {
    type Entries = [UdpEntry; 0];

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

/// A set of two TCP sockets, each with a connection asked for.
fn two_opening() -> (SocketSet<Rows<2>, NoUdp>, [TcpHandle; 2]) {
    let config = fictionet_layer_udp::Config {
        sockets: 0,
        entries: 1,
        payload_bytes: MIN_RECEIVE_BUFFER,
    };
    let arenas = fictionet_layer_udp::Arenas {
        rows: [],
        addresses: Addresses::NONE,
    };
    let udp = Udp::new(&config, &HostConfig::ZERO, arenas).expect("the arenas fit");
    let capacities = Capacities {
        tcp_receive: 64,
        tcp_send: 64,
        udp_entries: 1,
        udp_payload: MIN_RECEIVE_BUFFER,
    };
    let tcp = (host(), [TcpEntry::EMPTY; 2]);
    let mut set = SocketSet::new(7, tcp, (udp, []), capacities).expect("a set");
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
