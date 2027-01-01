//! Each socket has buffers of the sizes given where it is opened.

use std::mem::MaybeUninit;
use std::net::Ipv4Addr;

use fictionet_core::{Cidr, Endpoint, Time};
use fictionet_net::address::HardwareAddress;
use fictionet_net::error::{BindError, ConnectError, LayoutError, ListenError, UdpSendError};
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{DfMode, Ipv4Options, UdpBuffers, UdpOptions};
use fictionet_net::{BorrowedNet, Limits, Net, OwnedNet, TcpStream, UdpMetadata, UdpSocket};

use super::allocator::Ledger;
use super::secrets_of;

const ADDRESS: Ipv4Addr = Ipv4Addr::new(10, 0, 0, 1);
const OTHER: Ipv4Addr = Ipv4Addr::new(10, 0, 0, 2);
/// The blocks of one TCP socket: two buffers and three run tables.
const TCP_BLOCKS: usize = 5;
/// The blocks of one UDP socket: the entries and the octets of two queues.
const UDP_BLOCKS: usize = 4;

const fn tcp(receive: usize, send: usize) -> TcpBuffers {
    TcpBuffers::new().receive_bytes(receive).send_bytes(send)
}

const fn udp(datagrams: usize, bytes: usize) -> UdpBuffers {
    UdpBuffers::new().datagrams(datagrams).bytes(bytes)
}

fn on_heap<'l>(ledger: &'l Ledger, device: &mut Loopback) -> OwnedNet<&'l Ledger> {
    let mut net = Net::builder(HardwareAddress::Ip, secrets_of(1, 1))
        .tcp_capacity(4)
        .udp_capacity(4)
        .allocator(ledger)
        .build(device, Time::ZERO)
        .expect("a network");
    net.set_ip_addrs(&[Cidr::new(ADDRESS.into(), 24).expect("a prefix")])
        .expect("an address");
    net
}

fn in_array<'m>(
    limits: Limits<'_>,
    memory: &'m mut [MaybeUninit<u8>],
    device: &mut Loopback,
) -> BorrowedNet<'m> {
    let mut net = Net::builder_in(HardwareAddress::Ip, secrets_of(1, 1), limits)
        .build_in(memory, device, Time::ZERO)
        .expect("a network");
    net.set_ip_addrs(&[Cidr::new(ADDRESS.into(), 24).expect("a prefix")])
        .expect("an address");
    net
}

fn array(limits: Limits<'_>) -> Vec<MaybeUninit<u8>> {
    vec![MaybeUninit::uninit(); limits.memory_bytes()]
}

/// The two sizes of a connection.
macro_rules! sizes {
    ($net:expr, $stream:expr) => {{
        let status = $net.tcp($stream).status().expect("it is open");
        (status.recv_capacity, status.send_capacity)
    }};
}

/// The datagrams and the octets of a socket's two queues.
macro_rules! queues {
    ($net:expr, $socket:expr) => {{
        let status = $net.udp($socket).status().expect("it is open");
        assert_eq!(status.packet_recv_capacity, status.packet_send_capacity);
        assert_eq!(status.payload_recv_capacity, status.payload_send_capacity);
        (status.packet_recv_capacity, status.payload_recv_capacity)
    }};
}

#[test]
fn connections_of_one_network_differ_in_size() {
    let ledger = Ledger::new(usize::MAX);
    let mut device = Loopback::new(Medium::Ip);
    let mut net = on_heap(&ledger, &mut device);
    let options = TcpOptions::new();
    let mut listener = net.listen(80, 1, tcp(3000, 4000), options).expect("open");
    let client = net
        .connect((ADDRESS, 80), 5000, tcp(100_000, 50), options)
        .expect("open");
    let standard = net
        .connect((ADDRESS, 81), 5001, TcpBuffers::new(), options)
        .expect("open");
    for _ in 0..8 {
        net.poll(Time::ZERO, &mut device);
    }
    let server = net.accept(&mut listener).expect("open").expect("a client");
    assert_eq!(sizes!(net, &client), (100_000, 50));
    assert_eq!(sizes!(net, &server), (3000, 4000));
    assert_eq!(sizes!(net, &standard), (65_536, 65_536));
    // They hold as much as they say.
    assert_eq!(net.tcp_mut(&server).send(&[7; 5000]), Ok(4000));
    assert_eq!(net.tcp_mut(&client).send(&[7; 5000]), Ok(50));
}

#[test]
fn udp_sockets_of_one_network_differ_in_size() {
    let ledger = Ledger::new(usize::MAX);
    let mut device = Loopback::new(Medium::Ip);
    let mut net = on_heap(&ledger, &mut device);
    let options = UdpOptions::new();
    let small = net.bind_udp(1, udp(2, 1500), options).expect("open");
    let large = net.bind_udp(2, udp(64, 9000), options).expect("open");
    let standard = net.bind_udp(3, UdpBuffers::new(), options).expect("open");
    assert_eq!(queues!(net, &small), (2, 1500));
    assert_eq!(queues!(net, &large), (64, 9000));
    assert_eq!(queues!(net, &standard), (16, 65_536));
    for sent in 0..3 {
        let full = net.udp_mut(&small).send_to(&[7; 10], (ADDRESS, 2)).is_err();
        assert_eq!(full, sent == 2);
    }
}

#[test]
fn a_udp_socket_refuses_a_datagram_by_its_own_size() {
    let ledger = Ledger::new(usize::MAX);
    let mut device = Loopback::new(Medium::Ip);
    let mut net = on_heap(&ledger, &mut device);
    let both = [ADDRESS, OTHER].map(|address| Cidr::new(address.into(), 24).expect("a prefix"));
    net.set_ip_addrs(&both).expect("two addresses");
    let options = UdpOptions::new();
    let small = net
        .bind_udp((ADDRESS, 1), udp(2, 1452), options)
        .expect("open");
    let large = net
        .bind_udp((OTHER, 1), udp(4, 9000), options)
        .expect("the same port on another address");
    // The source is the socket's own address, then the other socket's.
    for (small_source, large_source) in [(None, None), (Some(OTHER), Some(ADDRESS))] {
        let to = |source: Option<Ipv4Addr>| {
            UdpMetadata::new(Endpoint::new(ADDRESS.into(), 99), source.map(Into::into))
        };
        let refused = net.udp_mut(&small).send_to(&[7; 1460], to(small_source));
        assert_eq!(refused, Err(UdpSendError::TooLarge), "{small_source:?}");
        let taken = net.udp_mut(&large).send_to(&[7; 1460], to(large_source));
        assert_eq!(taken, Ok(()), "{large_source:?}");
        let taken = net.udp_mut(&small).send_to(&[7; 100], to(small_source));
        assert_eq!(taken, Ok(()), "{small_source:?}");
    }
}

/// It would not fit later either. One that fits once others have gone is asked for
/// again. The IP options in front of the data take room too.
#[test]
fn a_datagram_longer_than_the_send_queue_is_too_large_at_any_time() {
    let router_alert = Ipv4Options::new(&[148, 4, 0, 0]).expect("options");
    for (options, most) in [
        (UdpOptions::new(), 1452),
        (UdpOptions::new().ip_options(router_alert), 1448),
    ] {
        let ledger = Ledger::new(usize::MAX);
        let mut device = Loopback::new(Medium::Ip);
        let mut net = on_heap(&ledger, &mut device);
        let socket = net.bind_udp(1, udp(2, 1452), options).expect("open");
        let to = (ADDRESS, 2);
        let data = [7; 1453];
        for now in 1..4 {
            for answer in [Ok(()), Err(UdpSendError::WouldBlock)] {
                let mut socket = net.udp_mut(&socket);
                let sent = socket.send_to(&data[..=most], to);
                assert_eq!(sent, Err(UdpSendError::TooLarge));
                let placed = socket.reserve(most + 1, to).map(|_| ());
                assert_eq!(placed, Err(UdpSendError::TooLarge));
                let filled = socket.send_to_with(most + 1, to, |_| Some(()));
                assert_eq!(filled, Err(UdpSendError::TooLarge));
                assert_eq!(socket.send_to(&data[..most], to), answer);
            }
            net.poll(Time::from_millis(now), &mut device);
        }
    }
}

#[test]
fn a_socket_reads_back_the_settings_it_was_opened_with() {
    let ledger = Ledger::new(usize::MAX);
    let mut device = Loopback::new(Medium::Ip);
    let mut net = on_heap(&ledger, &mut device);
    let tcp = TcpOptions::new().nagle(false).hop_limit(Some(7)).tos(8);
    let stream = net.connect((ADDRESS, 80), LocalPort::Any, TcpBuffers::new(), tcp);
    let read = net.tcp(&stream.expect("open")).options().expect("open");
    assert_eq!(
        (read.get_nagle(), read.get_hop_limit(), read.get_tos()),
        (false, Some(7), 8)
    );
    let udp = UdpOptions::new().hop_limit(Some(9)).df_mode(DfMode::Do);
    let socket = net.bind_udp(1, UdpBuffers::new(), udp);
    let read = net.udp(&socket.expect("open")).options().expect("open");
    assert_eq!(
        (read.get_hop_limit(), read.get_df_mode()),
        (Some(9), DfMode::Do)
    );
}

#[test]
fn a_capacity_is_of_places_and_not_of_buffers() {
    let ledger = Ledger::new(usize::MAX);
    let mut device = Loopback::new(Medium::Ip);
    let mut net = Net::builder(HardwareAddress::Ip, secrets_of(1, 1))
        .tcp_capacity(20)
        .udp_capacity(10)
        .allocator(&ledger)
        .build(&mut device, Time::ZERO)
        .expect("a network");
    ledger.keep_tables();
    for port in 1..=20 {
        let before = ledger.live();
        let _open = net
            .listen(port, 1, tcp(10, 10), TcpOptions::new())
            .expect("a place");
        assert_eq!(ledger.live(), before + TCP_BLOCKS);
    }
    for port in 1..=10 {
        let before = ledger.live();
        let _open = net
            .bind_udp(port, udp(1, 1500), UdpOptions::new())
            .expect("a place");
        assert_eq!(ledger.live(), before + UDP_BLOCKS);
    }
    let past = net.listen(21, 1, tcp(10, 10), TcpOptions::new());
    assert_eq!(past.err(), Some(ListenError::Full));
    let past = net.bind_udp(11, udp(1, 1500), UdpOptions::new());
    assert_eq!(past.err(), Some(BindError::Full));
}

#[test]
fn a_closed_udp_socket_gives_its_memory_back() {
    let ledger = Ledger::new(usize::MAX);
    let mut device = Loopback::new(Medium::Ip);
    let mut net = on_heap(&ledger, &mut device);
    let empty = ledger.live();
    let bind = |net: &mut OwnedNet<_>| -> UdpSocket {
        net.bind_udp(1, UdpBuffers::new(), UdpOptions::new())
            .expect("open")
    };
    let socket = bind(&mut net);
    net.close(socket).expect("it was open");
    assert_eq!(ledger.live(), empty, "in the call, with nothing to send");
    let socket = bind(&mut net);
    assert_eq!(net.udp_mut(&socket).send_to(b"bye", (ADDRESS, 9)), Ok(()));
    net.close(socket).expect("it was open");
    assert_eq!(ledger.live(), empty + UDP_BLOCKS, "it still has to send");
    net.poll(Time::ZERO, &mut device);
    assert_eq!(ledger.live(), empty, "in the poll that sent the last one");
}

#[test]
fn a_refused_udp_block_leaves_every_socket_as_it_was() {
    let ledger = Ledger::new(usize::MAX);
    let mut device = Loopback::new(Medium::Ip);
    let mut net = on_heap(&ledger, &mut device);
    let first = net
        .bind_udp(1, udp(4, 2000), UdpOptions::new())
        .expect("open");
    let closed = net.bind_udp(2, udp(4, 2000), UdpOptions::new());
    net.close(closed.expect("open")).expect("it was open");
    let before = ledger.live();
    for granted in 0..UDP_BLOCKS {
        ledger.grant(granted);
        let refused = net.bind_udp(2, udp(9, 3000), UdpOptions::new());
        assert_eq!(refused.err(), Some(BindError::Full), "{granted}");
        assert_eq!(ledger.live(), before, "{granted}");
    }
    assert_eq!(queues!(net, &first), (4, 2000));
}

#[test]
fn sizes_that_no_socket_can_have_are_refused() {
    let ledger = Ledger::new(usize::MAX);
    let mut device = Loopback::new(Medium::Ip);
    let mut net = on_heap(&ledger, &mut device);
    let before = ledger.live();
    let huge = tcp(usize::MAX, 10);
    let refused = net.listen(80, 1, huge, TcpOptions::new()).err();
    assert_eq!(refused, Some(ListenError::InvalidOption));
    let refused = net.connect((ADDRESS, 80), 5000, huge, TcpOptions::new());
    assert_eq!(refused.err(), Some(ConnectError::InvalidOption));
    for bad in [udp(0, 2000), udp(1, 1451), udp(usize::MAX, 2000)] {
        let refused = net.bind_udp(1, bad, UdpOptions::new()).err();
        assert_eq!(refused, Some(BindError::InvalidOption), "{bad:?}");
    }
    assert_eq!(ledger.live(), before);
}

#[test]
fn an_open_in_an_array_takes_the_smallest_socket_that_is_large_enough() {
    let groups = [
        (1, tcp(9000, 1000)),
        (2, tcp(2000, 2000)),
        (1, tcp(1000, 3000)),
    ];
    let limits = Limits::new().tcp(&groups);
    let (mut memory, mut device) = (array(limits), Loopback::new(Medium::Ip));
    let mut net = in_array(limits, &mut memory, &mut device);
    let mut port = 5000;
    let mut open = |net: &mut BorrowedNet<'_>, receive, send| -> Result<TcpStream, _> {
        port += 1;
        let buffers = tcp(receive, send);
        net.connect((ADDRESS, 80), port, buffers, TcpOptions::new())
    };
    // Both groups of 4,000 octets are large enough: the first of them.
    let first = open(&mut net, 1000, 1000).expect("a free one");
    assert_eq!(sizes!(net, &first), (2000, 2000));
    // Only the last has room to send so much.
    let second = open(&mut net, 10, 2500).expect("a free one");
    assert_eq!(sizes!(net, &second), (1000, 3000));
    assert_eq!(open(&mut net, 10, 2500).err(), Some(ConnectError::Full));
    let third = open(&mut net, 1000, 1000).expect("a free one");
    assert_eq!(sizes!(net, &third), (2000, 2000));
    // The small ones are taken.
    let fourth = open(&mut net, 1000, 1000).expect("a free one");
    assert_eq!(sizes!(net, &fourth), (9000, 1000));
    assert_eq!(open(&mut net, 1, 1).err(), Some(ConnectError::Full));
    // A closed one is free again, with the size it had.
    net.abort(second).expect("it was open");
    net.poll(Time::ZERO, &mut device);
    let again = open(&mut net, 1, 1).expect("a free one");
    assert_eq!(sizes!(net, &again), (1000, 3000));
}

#[test]
fn a_udp_socket_in_an_array_is_chosen_by_octets_and_then_by_datagrams() {
    let groups = [
        (1, udp(4, 9000)),
        (1, udp(8, 2000)),
        (2, udp(4, 2000)),
        (1, udp(32, 2000)),
    ];
    let limits = Limits::new().udp(&groups);
    let (mut memory, mut device) = (array(limits), Loopback::new(Medium::Ip));
    let mut net = in_array(limits, &mut memory, &mut device);
    let wants = [
        (udp(1, 1500), Ok((4, 2000))),
        (udp(16, 1500), Ok((32, 2000))),
        (udp(16, 1500), Err(BindError::Full)),
        (udp(1, 1500), Ok((4, 2000))),
        (udp(1, 1500), Ok((8, 2000))),
        (udp(1, 1500), Ok((4, 9000))),
        (udp(1, 1500), Err(BindError::Full)),
    ];
    for (port, (want, given)) in (1..).zip(wants) {
        let open = net.bind_udp(port, want, UdpOptions::new());
        assert_eq!(open.map(|socket| queues!(net, &socket)), given, "{port}");
    }
}

#[test]
fn a_backlog_in_an_array_takes_its_sockets_at_the_open() {
    let groups = [(3, tcp(2000, 2000))];
    let limits = Limits::new().tcp(&groups);
    let (mut memory, mut device) = (array(limits), Loopback::new(Medium::Ip));
    let mut net = in_array(limits, &mut memory, &mut device);
    let options = TcpOptions::new();
    let small = tcp(1, 1);
    let refused = net.listen(80, 4, small, options).err();
    assert_eq!(refused, Some(ListenError::Full));
    // The refused call has kept none of them.
    let listener = net.listen(80, 3, small, options).expect("three are free");
    assert_eq!(
        net.listen(81, 1, small, options).err(),
        Some(ListenError::Full)
    );
    net.close(listener).expect("it was open");
    assert!(net.listen(81, 3, small, options).is_ok());
}

#[test]
fn an_array_without_sockets_has_none() {
    let limits = Limits::new();
    let (mut memory, mut device) = (array(limits), Loopback::new(Medium::Ip));
    let mut net = in_array(limits, &mut memory, &mut device);
    let refused = net.listen(80, 1, tcp(1, 1), TcpOptions::new());
    assert_eq!(refused.err(), Some(ListenError::Full));
    let refused = net.bind_udp(1, udp(1, 1500), UdpOptions::new());
    assert_eq!(refused.err(), Some(BindError::Full));
}

#[test]
fn groups_that_can_not_be_have_no_size() {
    let of_tcp = |group| Limits::new().tcp(&[group]).try_memory_bytes().err();
    let of_udp = |group| Limits::new().udp(&[group]).try_memory_bytes().err();
    let (bad, large) = (
        Some(LayoutError::InvalidConfig),
        Some(LayoutError::Overflow),
    );
    assert_eq!(of_tcp((1, tcp(usize::MAX, 0))), bad);
    assert_eq!(of_tcp((usize::MAX, tcp(1, 1))), large);
    assert_eq!(of_udp((1, udp(0, 2000))), bad);
    assert_eq!(of_udp((1, udp(1, 1451))), bad);
    assert_eq!(of_udp((usize::MAX, udp(1, 2000))), large);
    let (one, two) = ([(1, tcp(10, 20))], [(1, tcp(10, 20)), (2, tcp(30, 40))]);
    assert!(Limits::new().tcp(&one).memory_bytes() < Limits::new().tcp(&two).memory_bytes());
}
