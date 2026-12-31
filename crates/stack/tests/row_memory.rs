//! A socket set is made only on rows that come with memory where each keeps
//! its own, and without where a socket takes it when it opens.
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "a test fails by panicking"
)]

use fictionet_layer_tcp::{
    Arenas as TcpArenas, Config as TcpConfig, Conn, NO_RESET, Owed, Run, Tcp,
};
use fictionet_layer_udp::{
    Addresses, Arenas as UdpArenas, Bootstrap, Config as UdpConfig, HostConfig, MIN_RECEIVE_BUFFER,
    Meta, Queue, Socket, SourceCheck, Udp,
};
use fictionet_stack::sockets::{NewError, SocketSet, TcpEntry, TcpMemory, UdpEntry, UdpMemory};

/// Memory whose rows take theirs when a socket opens, if `AT_OPEN`.
struct Rows<const AT_OPEN: bool>;

impl<const AT_OPEN: bool> fictionet_layer_tcp::Memory for Rows<AT_OPEN> {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

impl<const AT_OPEN: bool> TcpMemory for Rows<AT_OPEN> {
    type Entries = Vec<TcpEntry>;
    const AT_OPEN: bool = AT_OPEN;
}

impl<const AT_OPEN: bool> fictionet_layer_udp::Memory for Rows<AT_OPEN> {
    type Meta = Vec<Meta>;
    type Payload = Vec<u8>;
    type Rows = Vec<Socket<Vec<Meta>, Vec<u8>>>;
    type Addresses = Addresses;
    const BOOTSTRAP: Bootstrap = Bootstrap::Off;
}

impl<const AT_OPEN: bool> UdpMemory for Rows<AT_OPEN> {
    type Entries = Vec<UdpEntry>;
    const AT_OPEN: bool = AT_OPEN;
    fn set_addresses(held: &mut Addresses, addresses: Addresses) {
        *held = addresses;
    }
}

/// The places of a TCP row: of its receive buffer, its send buffer and its
/// scoreboard.
type TcpPlaces = (usize, usize, usize);

const NONE: TcpPlaces = (0, 0, 0);
const FULL: TcpPlaces = (512, 512, 8);

/// The answer to a set with a TCP row for each of `tcp`, and for each of `udp`
/// a UDP row, with queues when it is `true`.
fn set<const TCP_AT_OPEN: bool, const UDP_AT_OPEN: bool>(
    tcp: &[TcpPlaces],
    udp: &[bool],
) -> Result<(), NewError> {
    let config = TcpConfig {
        connections: tcp.len(),
        resets: 1,
    };
    let rows = tcp.iter().map(|&(receive, send, scoreboard)| {
        let runs = |places| vec![Run::EMPTY; places];
        Conn::closed_with_flight(
            vec![0; receive],
            vec![0; send],
            Vec::new(),
            runs(scoreboard),
            Vec::new(),
        )
    });
    let arenas = TcpArenas {
        rows: rows.collect(),
        owed: vec![NO_RESET],
    };
    let host = Tcp::<Rows<TCP_AT_OPEN>>::new(&config, arenas, [7; 32]).expect("the buffers fit");
    let rows = udp.iter().map(|&queues| {
        let (datagrams, bytes) = if queues {
            (2, MIN_RECEIVE_BUFFER)
        } else {
            (0, 0)
        };
        let queue = || Queue::new(vec![Meta::EMPTY; datagrams], vec![0; bytes]);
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
    });
    let arenas = UdpArenas {
        rows: rows.collect(),
        addresses: Addresses::NONE,
    };
    let config = UdpConfig { sockets: udp.len() };
    let layer =
        Udp::<Rows<UDP_AT_OPEN>>::new(&config, &HostConfig::ZERO, arenas).expect("the queues fit");
    SocketSet::new(
        1,
        (host, vec![TcpEntry::EMPTY; tcp.len()]),
        (layer, vec![UdpEntry::EMPTY; udp.len()]),
    )
    .map(drop)
}

#[test]
fn a_set_is_made_on_rows_with_the_memory_their_kind_starts_with() {
    assert_eq!(set::<false, false>(&[FULL, FULL], &[true, true]), Ok(()));
    assert_eq!(set::<true, true>(&[NONE, NONE], &[false, false]), Ok(()));
    assert_eq!(set::<true, false>(&[NONE], &[true]), Ok(()));
    assert_eq!(set::<false, true>(&[FULL], &[false]), Ok(()));
    assert_eq!(set::<false, false>(&[], &[]), Ok(()));
    assert_eq!(set::<true, true>(&[], &[]), Ok(()));
    // One place is memory, whichever it is.
    for row in [(1, 0, 0), (0, 1, 0), (0, 0, 1)] {
        assert_eq!(set::<false, false>(&[row], &[]), Ok(()));
    }
}

#[test]
fn tcp_rows_with_memory_are_refused_where_a_socket_takes_it() {
    for row in [FULL, (1, 0, 0), (0, 1, 0), (0, 0, 1)] {
        assert_eq!(
            set::<true, true>(&[NONE, row], &[]),
            Err(NewError::RowMemory)
        );
    }
}

#[test]
fn tcp_rows_without_memory_are_refused_where_each_keeps_its_own() {
    assert_eq!(
        set::<false, false>(&[FULL, NONE], &[]),
        Err(NewError::RowMemory)
    );
    assert_eq!(
        set::<false, false>(&[NONE, FULL], &[]),
        Err(NewError::RowMemory)
    );
}

#[test]
fn udp_rows_with_queues_are_refused_where_a_socket_takes_them() {
    assert_eq!(
        set::<true, true>(&[], &[false, true]),
        Err(NewError::RowMemory)
    );
}

#[test]
fn udp_rows_without_queues_are_refused_where_each_keeps_its_own() {
    assert_eq!(
        set::<false, false>(&[], &[true, false]),
        Err(NewError::RowMemory)
    );
    assert_eq!(
        set::<false, false>(&[], &[false, true]),
        Err(NewError::RowMemory)
    );
}
