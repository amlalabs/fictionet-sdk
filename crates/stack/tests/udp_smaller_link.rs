//! A socket set queues datagrams on one interface and is then polled on an
//! interface of a smaller link MTU. Each datagram that no longer fits is
//! refused at its socket's turn, and that socket reads the size that goes.
//! A link under 1280 octets has no IPv6 (RFC 8200 section 5), so its host
//! holds no source of an IPv6 datagram, which is refused for that. A set that
//! was never polled takes no datagram that is too long for the link.

use fictionet_block::{Block, Boxed};
use std::alloc::Global;
use std::collections::VecDeque;

use fictionet_core::{Address, Cidr, DadSource, Endpoint, Ipv4IdKey, NdSource, PortSource, Time};
use fictionet_interface_datagrams::SendRefusal;
use fictionet_layer_ip::SendOptions;
use fictionet_layer_tcp::{Conn, Run, Tcp};
use fictionet_layer_udp::{
    Addresses, Bootstrap, HostConfig, Meta, Queue, Socket, SourceCheck, Udp,
};
use fictionet_stack::device::{Device, DeviceCapabilities, Medium};
use fictionet_stack::iface::InterfaceOf;
use fictionet_stack::sockets::{
    ListenEndpoint, SocketSet, TcpEntry, TcpMemory, UdpBuffers, UdpEntry, UdpError, UdpMemory,
    UdpOptions, UdpSendError, UdpTo,
};

const UDP: UdpBuffers = UdpBuffers::new().datagrams(ENTRIES).bytes(PAYLOAD);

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

type Interface =
    InterfaceOf<fictionet_layer_link::OwnedLink<Global>, fictionet_layer_ip::OwnedIp<Global>>;

struct HeapTcp;

impl fictionet_layer_tcp::Memory for HeapTcp {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<fictionet_layer_tcp::Owed>;
}

impl TcpMemory for HeapTcp {
    type Entries = Vec<TcpEntry>;
}

struct HeapUdp;

impl fictionet_layer_udp::Memory for HeapUdp {
    type Meta = Vec<Meta>;
    type Payload = Vec<u8>;
    type Rows = Vec<Socket<Vec<Meta>, Vec<u8>>>;
    type Addresses = Addresses;
    const BOOTSTRAP: Bootstrap = Bootstrap::Off;
}

impl UdpMemory for HeapUdp {
    type Entries = Vec<UdpEntry>;

    fn set_addresses(held: &mut Addresses, addresses: Addresses) {
        *held = addresses;
    }
}

const SOCKETS: usize = 4;
const ENTRIES: usize = 4;
const PAYLOAD: usize = 8192;

/// A set of UDP sockets alone.
fn sockets() -> SocketSet<HeapTcp, HeapUdp> {
    let tcp_config = fictionet_layer_tcp::Config {
        connections: 0,
        resets: fictionet_layer_tcp::RESETS,
    };
    let tcp = Tcp::new(
        &tcp_config,
        fictionet_layer_tcp::Arenas {
            rows: Vec::new(),
            owed: vec![fictionet_layer_tcp::NO_RESET; fictionet_layer_tcp::RESETS],
        },
        [1; 32],
    )
    .expect("a TCP layer");
    let queue = || Queue::new(vec![Meta::EMPTY; ENTRIES], vec![0; PAYLOAD]);
    let row = || Socket {
        port: 0,
        waiting: 0,
        address: None,
        checked4: SourceCheck::Unchecked,
        checked6: SourceCheck::Unchecked,
        remote: None,
        bootstrap: Bootstrap::Off,
        rx: queue(),
        tx: queue(),
    };
    let udp = Udp::new(
        &fictionet_layer_udp::Config { sockets: SOCKETS },
        &HostConfig {
            ephemeral_key: [2; 32],
            ..HostConfig::ZERO
        },
        fictionet_layer_udp::Arenas {
            rows: (0..SOCKETS).map(|_| row()).collect(),
            addresses: Addresses::NONE,
        },
    )
    .expect("a UDP layer");
    SocketSet::new(1, (tcp, Vec::new()), (udp, vec![UdpEntry::EMPTY; SOCKETS])).expect("a set")
}

/// A bare IP link of `mtu` that keeps what it is given while it has room,
/// and brings nothing.
struct Wire {
    mtu: usize,
    room: bool,
    frame: Vec<u8>,
    sent: VecDeque<Vec<u8>>,
}

impl Device for Wire {
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: self.mtu,
            loopback: false,
        }
    }
    fn receive(&mut self, _: Time) -> Option<&[u8]> {
        None
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Time, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        self.room.then_some(&mut self.frame)
    }
    fn send(&mut self) {
        self.sent.push_back(core::mem::take(&mut self.frame));
    }
}

const LOCAL: [u8; 4] = [10, 0, 0, 1];
const PEER: Address = Address::V4([10, 0, 0, 2]);

const fn v6(last: u8) -> Address {
    Address::V6([0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, last])
}

fn held(address: Address, prefix_len: u8) -> Cidr {
    Cidr::new(address, prefix_len).unwrap()
}

/// An interface on a link of `mtu`.
fn on_link(mtu: usize) -> (Interface, Wire) {
    let mut wire = Wire {
        mtu,
        room: true,
        frame: Vec::new(),
        sent: VecDeque::new(),
    };
    let sources = fictionet_layer_link::Sources {
        nd: NdSource::new([3; 32]),
        dad: DadSource::new([4; 32]),
    };
    let iface = Interface::new(
        host_arenas(),
        ip_arenas(1500, 16),
        None,
        sources,
        PortSource::new([5; 32]),
        Ipv4IdKey::new([6; 32]),
        1500,
        &mut wire,
        Time::ZERO,
    )
    .expect("an interface");
    (iface, wire)
}

/// An interface on a link of `mtu` that holds `addresses`, given `changes`
/// times over: a set takes the settings of an interface that changed as often
/// as the one it was last polled on for the same, so each interface a set
/// meets has changed more often than the last.
fn on_link_with(mtu: usize, addresses: &[[u8; 4]], changes: usize) -> (Interface, Wire) {
    let addresses: Vec<_> = addresses
        .iter()
        .map(|a| held(Address::V4(*a), 24))
        .collect();
    let (mut iface, wire) = on_link(mtu);
    let mut other = sockets();
    for _ in 0..changes {
        // The addresses it has already would be no change.
        assert!(iface.set_ip_addrs(&[], &mut other));
        assert!(iface.set_ip_addrs(&addresses, &mut other));
    }
    (iface, wire)
}

/// Polls `iface` at `at` and then each time `poll_at` asks, until it asks no
/// more.
fn settle(
    iface: &mut Interface,
    link: &mut Wire,
    set: &mut SocketSet<HeapTcp, HeapUdp>,
    mut now: Time,
) {
    let mut polls = 0;
    while let Some(at) = iface.poll_at(now, set) {
        assert!(polls < 100, "the polls asked for end");
        polls += 1;
        if at.as_micros() > now.as_micros() {
            now = at;
        }
        iface.poll(now, link, set);
    }
}

/// Sockets 0 and 1 queue two IPv6 datagrams each and socket 2 one IPv4
/// datagram of 1400 octets, on a link of 1500. Behind them each socket
/// queues an IPv4 datagram of 5 octets. On a link of 1279 the 5 octets of
/// every socket go, nothing stays queued, and each socket reads its own
/// refusal: the source for sockets 0 and 1, as that host has no IPv6 address
/// (RFC 1122 section 3.3.4.2), 1259 octets of UDP over IPv4 (1279 less IPv4's
/// 20) for socket 2, and none for socket 3. The polls come only when
/// `poll_at` asks.
#[test]
fn datagrams_too_long_for_the_new_link_tell_their_sockets_and_those_behind_them_go() {
    let mut set = sockets();
    let (mut wide, mut wide_wire) = on_link(1500);
    assert!(wide.set_ip_addrs(&[held(Address::V4(LOCAL), 24), held(v6(1), 64)], &mut set));
    wide.poll(Time::ZERO, &mut wide_wire, &mut set);
    let handles = [0u8, 1, 2, 3].map(|i| {
        let h = set.add_udp(&UDP).expect("a free row");
        let port = 1000 + u16::from(i);
        let local = ListenEndpoint {
            address: None,
            port,
        };
        wide.bind_udp(&mut set, h, local).expect("bound");
        h
    });
    let to = |address| UdpTo {
        remote: Endpoint {
            address,
            port: 2000,
        },
        local: None,
    };
    let mut queue = |i: usize, data: &[u8], address| {
        let queued = set
            .udp_mut()
            .send_slice(&wide, handles[i], data, &to(address));
        assert_eq!(queued, Ok(()), "socket {i} queues {} octets", data.len());
    };
    for i in [0, 1] {
        queue(i, b"data", v6(2));
        queue(i, b"data", v6(2));
    }
    queue(2, &[7; 1400], PEER);
    for i in 0..SOCKETS {
        queue(i, &[i as u8; 5], PEER);
    }

    let (mut narrow, mut link) = on_link_with(1279, &[LOCAL], 2);
    settle(&mut narrow, &mut link, &mut set, Time::ZERO);
    let mut went: Vec<Vec<u8>> = link.sent.iter().map(|p| p[28..].to_vec()).collect();
    went.sort();
    assert_eq!(went, [0u8, 1, 2, 3].map(|i| vec![i; 5]));
    let refused = |most| Some(UdpError::Refused(SendRefusal::TooLarge(most)));
    let source_gone = Some(UdpError::Refused(SendRefusal::Arguments));
    let due = [source_gone, source_gone, refused(1259), None];
    for (i, h) in handles.into_iter().enumerate() {
        assert_eq!(
            set.udp().status(h).expect("live").send_queue,
            0,
            "socket {i}"
        );
        assert_eq!(set.udp_mut().take_error(h), Ok(due[i]), "socket {i}");
    }
}

/// A datagram with 4 octets of IP options waits when the link shrinks from 1500 to 1279. Its
/// socket reads the size that goes with those options: 1279 less IPv4's 20 and their 4.
#[test]
fn the_size_that_goes_leaves_room_for_the_options_of_the_datagram() {
    let mut set = sockets();
    let (mut wide, mut wide_wire) = on_link_with(1500, &[LOCAL], 1);
    wide.poll(Time::ZERO, &mut wide_wire, &mut set);
    let h = set.add_udp(&UDP).expect("a free row");
    let local = ListenEndpoint {
        address: None,
        port: 1000,
    };
    wide.bind_udp(&mut set, h, local).expect("bound");
    let alert = SendOptions::new(&[148, 4, 0, 0]).expect("four octets");
    let mut udp = set.udp_mut();
    let options = UdpOptions::new().ip_options(alert);
    assert_eq!(udp.by_ref().set_options(h, &options), Ok(()));
    let to = UdpTo {
        remote: Endpoint {
            address: PEER,
            port: 2000,
        },
        local: None,
    };
    assert_eq!(udp.by_ref().send_slice(&wide, h, &[7; 1400], &to), Ok(()));
    assert_eq!(udp.by_ref().status(h).expect("live").send_queue, 1404);
    // The options of what waits already stay as they were.
    assert_eq!(udp.set_options(h, &UdpOptions::new()), Ok(()));

    let (mut narrow, mut link) = on_link_with(1279, &[LOCAL], 2);
    settle(&mut narrow, &mut link, &mut set, Time::ZERO);
    assert_eq!(
        set.udp_mut().take_error(h),
        Ok(Some(UdpError::Refused(SendRefusal::TooLarge(1255))))
    );
}

/// A datagram goes with the IP options its socket had when its place was given: setting others
/// before it is written changes only those that come after.
#[test]
fn a_datagram_written_in_place_keeps_the_options_its_place_was_given_with() {
    let mut set = sockets();
    let (mut iface, mut link) = on_link_with(1500, &[LOCAL], 1);
    iface.poll(Time::ZERO, &mut link, &mut set);
    let h = set.add_udp(&UDP).expect("a free row");
    let local = ListenEndpoint {
        address: None,
        port: 1000,
    };
    iface.bind_udp(&mut set, h, local).expect("bound");
    let to = UdpTo {
        remote: Endpoint {
            address: PEER,
            port: 2000,
        },
        local: None,
    };
    let alert = SendOptions::new(&[148, 4, 0, 0]).expect("four octets");
    let mut udp = set.udp_mut();
    let options = UdpOptions::new().ip_options(alert);
    assert_eq!(udp.by_ref().set_options(h, &options), Ok(()));
    let room = udp.by_ref().send_room(&iface, h, 5, &to).expect("room");
    room.copy_from_slice(b"first");
    assert_eq!(udp.by_ref().set_options(h, &UdpOptions::new()), Ok(()));
    assert_eq!(udp.by_ref().send_written(&iface, h), Ok(()));
    assert_eq!(udp.send_slice(&iface, h, b"second", &to), Ok(()));

    settle(&mut iface, &mut link, &mut set, Time::ZERO);
    let went: Vec<_> = link.sent.iter().map(|p| p[20..].to_vec()).collect();
    assert_eq!(went.len(), 2);
    assert_eq!(
        (&went[0][..4], &went[0][12..]),
        (&[148, 4, 0, 0][..], &b"first"[..])
    );
    assert_eq!(&went[1][8..], b"second");
}

/// On a link of 1500 whose host holds 10.0.0.1 and 10.0.0.9, one socket
/// queues 5 octets from 10.0.0.9 and the next one 1400 from 10.0.0.1. The
/// set is then polled on a link of 1279 whose host holds 10.0.0.9 alone. That
/// link has no room: the 5 octets wait for it, and the turn of the 1400 does
/// not come. Then it is polled on a link of 1500 again, with 10.0.0.9. The
/// 1400 fit there and their source is no longer the host's: they do not
/// leave, and their socket reads that the source is refused, not the size.
/// The 5 octets go, and so does what the second socket sends next.
#[test]
fn a_datagram_that_fits_again_from_a_source_given_up_is_refused_for_its_source() {
    const OTHER: [u8; 4] = [10, 0, 0, 9];
    let mut set = sockets();
    let (mut wide, mut wide_wire) = on_link_with(1500, &[LOCAL, OTHER], 1);
    wide.poll(Time::ZERO, &mut wide_wire, &mut set);
    let [first, second] = [1000, 1001].map(|port| {
        let h = set.add_udp(&UDP).expect("a free row");
        let local = ListenEndpoint {
            address: None,
            port,
        };
        wide.bind_udp(&mut set, h, local).expect("bound");
        h
    });
    let from = |source| UdpTo {
        remote: Endpoint {
            address: PEER,
            port: 2000,
        },
        local: Some(Address::V4(source)),
    };
    let mut udp = set.udp_mut();
    let answer = udp
        .by_ref()
        .send_slice(&wide, first, b"small", &from(OTHER));
    assert_eq!(answer, Ok(()));
    let answer = udp.send_slice(&wide, second, &[7; 1400], &from(LOCAL));
    assert_eq!(answer, Ok(()));

    let (mut narrow, mut full) = on_link_with(1279, &[OTHER], 2);
    full.room = false;
    narrow.poll(Time::ZERO, &mut full, &mut set);
    assert_eq!(full.sent.len(), 0, "the link has no room");
    for (h, octets) in [(first, 5), (second, 1400)] {
        assert_eq!(set.udp().status(h).expect("live").send_queue, octets);
        assert_eq!(set.udp_mut().take_error(h), Ok(None), "nothing to tell yet");
    }

    let (mut again, mut link) = on_link_with(1500, &[OTHER], 3);
    settle(&mut again, &mut link, &mut set, Time::ZERO);
    assert_eq!(set.udp_mut().take_error(first), Ok(None));
    assert_eq!(
        set.udp_mut().take_error(second),
        Ok(Some(UdpError::Refused(SendRefusal::Arguments)))
    );
    assert_eq!(set.udp().status(second).expect("live").send_queue, 0);
    let answer = set
        .udp_mut()
        .send_slice(&again, second, b"after", &from(OTHER));
    assert_eq!(answer, Ok(()));
    settle(&mut again, &mut link, &mut set, Time::ZERO);
    let went: Vec<_> = link.sent.iter().map(|p| (&p[12..16], &p[28..])).collect();
    assert_eq!(
        went,
        [(&OTHER[..], &b"small"[..]), (&OTHER[..], &b"after"[..])]
    );
    assert_eq!(set.udp_mut().take_error(second), Ok(None));
}

/// A set that was never polled holds a datagram to the interface it is
/// queued on: 1472 octets of data over IPv4 on a link of 1500, 1452 over IPv6.
#[test]
fn a_set_never_polled_queues_no_datagram_past_the_link() {
    let (mut iface, mut link) = on_link(1500);
    let mut other = sockets();
    assert!(iface.set_ip_addrs(&[held(Address::V4(LOCAL), 24), held(v6(1), 64)], &mut other));
    // Another set is polled until the IPv6 address may be used.
    settle(&mut iface, &mut link, &mut other, Time::ZERO);
    let mut set = sockets();
    let h = set.add_udp(&UDP).expect("a free row");
    let local = ListenEndpoint {
        address: None,
        port: 1000,
    };
    iface.bind_udp(&mut set, h, local).expect("bound");
    for (address, source, most) in [(PEER, Address::V4(LOCAL), 1472), (v6(2), v6(1), 1452)] {
        let to = UdpTo {
            remote: Endpoint {
                address,
                port: 2000,
            },
            local: Some(source),
        };
        let data = vec![7; most + 1];
        let mut udp = set.udp_mut();
        assert_eq!(
            udp.by_ref().send_slice(&iface, h, &data, &to),
            Err(UdpSendError::TooLarge)
        );
        assert_eq!(udp.send_slice(&iface, h, &data[1..], &to), Ok(()));
    }
}
