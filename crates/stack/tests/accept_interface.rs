//! The native run beside the step law of `StackAccept.ProgramOf` for the calls on the interface:
//! what each of them leaves of the receive limit, of `any_ip` and of the clock, read back by public
//! calls alone.

use fictionet_block::{Block, Boxed};
use fictionet_core::{Address, Cidr, DadSource, Endpoint, Ipv4IdKey, NdSource, PortSource};
use fictionet_layer_ip::given::GivenRoute;
use fictionet_layer_tcp::{
    Arenas as TcpArenas, Config as TcpConfig, Conn, Memory as TcpLayerMemory, NO_RESET, Owed, Run,
    Tcp,
};
use fictionet_layer_udp::{
    Addresses, Arenas as UdpArenas, Bootstrap, Config as UdpConfig, HostConfig, MIN_RECEIVE_BUFFER,
    Memory as UdpLayerMemory, Meta, Queue, Socket, SourceCheck, Udp,
};
use fictionet_stack::device::{Device, DeviceCapabilities, Medium};
use fictionet_stack::iface::InterfaceOf;
use fictionet_stack::sockets::{
    ListenEndpoint, Listening, SocketSet, State, TcpBuffers, TcpEntry, TcpHandle, TcpMemory,
    TcpOptions, UdpBuffers, UdpEntry, UdpMemory, UdpTo,
};
use fictionet_stack::time::{Duration, Instant};
use std::alloc::Global;

const TCP: TcpBuffers = TcpBuffers::new()
    .receive_bytes(TCP_BUF)
    .send_bytes(TCP_BUF)
    .early_runs(TCP_RUNS);
const UDP: UdpBuffers = UdpBuffers::new()
    .datagrams(UDP_QUEUED)
    .bytes(MIN_RECEIVE_BUFFER);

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

/// A device that brings nothing and takes what it is given.
struct Wire {
    medium: Medium,
    frame: Vec<u8>,
}

impl Device for Wire {
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: self.medium,
            max_transmission_unit: 1514,
            loopback: false,
        }
    }
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        None
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {}
}

type Iface =
    InterfaceOf<fictionet_layer_link::OwnedLink<Global>, fictionet_layer_ip::OwnedIp<Global>>;

fn iface(medium: Medium, address: Option<[u8; 6]>) -> Iface {
    iface_from(medium, address, Instant::from_millis(7))
}

fn iface_from(medium: Medium, address: Option<[u8; 6]>, now: Instant) -> Iface {
    let mut wire = Wire {
        medium,
        frame: Vec::new(),
    };
    Iface::new(
        host_arenas(),
        ip_arenas(1500, 16),
        address,
        fictionet_layer_link::Sources {
            nd: NdSource::new([1; 32]),
            dad: DadSource::new([2; 32]),
        },
        PortSource::new([3; 32]),
        Ipv4IdKey::new([4; 32]),
        1500,
        &mut wire,
        now,
    )
    .expect("the MTU fits")
}

/// What the ledger holds of the interface: the receive limit, `any_ip` and the clock.
const fn held(iface: &Iface) -> (usize, bool, i64) {
    (
        iface.receive_limit(),
        iface.any_ip(),
        iface.now().total_micros(),
    )
}

/// An active OPEN that draws its local port.
fn connect(iface: &mut Iface, sockets: &mut SocketSet<FixedMem, FixedMem>) {
    let h = sockets.add_tcp(&TCP).expect("a free row");
    let to = Endpoint {
        address: Address::V4([10, 0, 0, 2]),
        port: 80,
    };
    assert_eq!(
        sockets
            .tcp_mut()
            .connect(h, iface, to, ListenEndpoint::default()),
        Ok(())
    );
}

/// The group calls, whatever they answer.
fn each_group(iface: &mut Iface, start: (usize, bool, i64)) {
    for group in [0xE000_0001_u32, 0xE000_00FB, 0x0A00_0001] {
        let joined = iface.join_group4(group);
        assert_eq!(held(iface), start, "join_group4 answered {joined}");
        let left = iface.leave_group4(group);
        assert_eq!(held(iface), start, "leave_group4 answered {left}");
    }
    for group in [0xFF02_0000_0000_0000_0000_0000_0000_00FB_u128, 1] {
        let joined = iface.join_group6(group);
        assert_eq!(held(iface), start, "join_group6 answered {joined}");
        let left = iface.leave_group6(group);
        assert_eq!(held(iface), start, "leave_group6 answered {left}");
    }
}

fn each(medium: Medium, address: Option<[u8; 6]>) {
    let mut iface = iface(medium, address);
    let start = held(&iface);
    assert_eq!(
        start.2, 7000,
        "the clock is the time the interface was made at"
    );

    let cidr = Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap();
    let mut sockets = fresh_sockets();
    for answer in [
        iface.set_ip_addrs(&[cidr], &mut sockets),
        iface.set_ip_addrs(&[cidr; 9], &mut sockets),
    ] {
        assert_eq!(held(&iface), start, "set_ip_addrs answered {answer}");
    }
    let route = GivenRoute {
        cidr: Cidr::ANY_V4,
        via_router: Address::V4([10, 0, 0, 254]),
        preferred_until: None,
        expires_at: None,
    };
    for answer in [iface.set_routes(&[route]), iface.set_routes(&[route; 9])] {
        assert_eq!(held(&iface), start, "set_routes answered {answer}");
    }
    each_group(&mut iface, start);
    for timeout in [Duration::from_secs(30), Duration::from_micros(0)] {
        let taken = iface.set_reassembly_timeout(timeout);
        assert_eq!(
            held(&iface),
            start,
            "set_reassembly_timeout answered {taken}"
        );
    }
    for asked in [
        Some([2, 0, 0, 0, 0, 9]),
        Some([0; 6]),
        Some([1, 0, 0, 0, 0, 0]),
        None,
    ] {
        let taken = iface.set_hardware_addr(asked);
        assert_eq!(held(&iface), start, "set_hardware_addr answered {taken}");
    }
    connect(&mut iface, &mut sockets);
    assert_eq!(held(&iface), start, "connect");
    let _ = iface.udp_max_sizes(Address::V4([10, 0, 0, 1]), Address::V4([10, 0, 0, 2]), 0);
    assert_eq!(held(&iface), start, "udp_max_sizes");

    for limit in [0, 60, usize::MAX] {
        iface.set_receive_limit(limit);
        assert_eq!(held(&iface), (limit, start.1, start.2), "set_receive_limit");
    }
    for on in [true, false, true] {
        iface.set_any_ip(on, &mut sockets);
        assert_eq!(held(&iface), (usize::MAX, on, start.2), "set_any_ip");
    }
}

#[test]
fn the_interface_calls_keep_the_limit_any_ip_and_the_clock_on_ethernet() {
    each(Medium::Ethernet, Some([2, 0, 0, 0, 0, 1]));
}

#[test]
fn the_interface_calls_keep_the_limit_any_ip_and_the_clock_on_bare_ip() {
    each(Medium::Ip, None);
}

/// What the ledger holds of what the program gave: the addresses, the routes, and whether a group
/// is joined. `set_routes` that answers true sets the routes read back and nothing else of these;
/// one that answers false, `connect` and `set_receive_limit` leave all of them.
#[test]
fn set_routes_connect_and_the_receive_limit_keep_what_was_given() {
    let mut iface = iface(Medium::Ethernet, Some([2, 0, 0, 0, 0, 1]));
    let cidr = Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap();
    let mut sockets = fresh_sockets();
    assert!(iface.set_ip_addrs(&[cidr], &mut sockets));
    assert!(iface.join_group4(0xE000_00FB));
    let route = GivenRoute {
        cidr: Cidr::ANY_V4,
        via_router: Address::V4([10, 0, 0, 254]),
        preferred_until: None,
        expires_at: None,
    };
    assert!(iface.routes().is_empty());
    assert!(iface.set_routes(&[route]));
    assert!(one_route(iface.routes(), &route));
    assert_eq!(iface.ip_addrs(), [cidr]);
    assert!(iface.has_group4(0xE000_00FB));
    assert!(!iface.set_routes(&[route; 9]));
    assert!(one_route(iface.routes(), &route));
    assert_eq!(iface.ip_addrs(), [cidr]);
    connect(&mut iface, &mut sockets);
    iface.set_receive_limit(60);
    assert!(one_route(iface.routes(), &route));
    assert_eq!(iface.ip_addrs(), [cidr]);
    assert!(iface.has_group4(0xE000_00FB));
    assert!(!iface.has_group4(0xE000_0001));
}

/// Whether `held` is the one route `route`.
fn one_route(held: &[GivenRoute], route: &GivenRoute) -> bool {
    held.len() == 1
        && held[0].cidr == route.cidr
        && held[0].via_router == route.via_router
        && held[0].preferred_until.is_none()
        && held[0].expires_at.is_none()
}

/// A fresh interface starts with the receive limit and time asked for, `any_ip` off, no
/// addresses, no routes, and no joined multicast groups.
#[test]
fn fresh_interface_holds_initial_ledger_state() {
    for (medium, address) in [
        (Medium::Ethernet, Some([2, 0, 0, 0, 0, 1])),
        (Medium::Ip, None),
    ] {
        let mut iface = iface(medium, address);
        iface.set_receive_limit(512);
        assert_eq!(iface.receive_limit(), 512);
        assert!(!iface.any_ip());
        assert_eq!(iface.now().total_micros(), 7000);
        assert_eq!(iface.addressing().n4, 0);
        assert_eq!(iface.addressing().n6, 0);
        assert_eq!(iface.ip_addrs(), []);
        assert!(iface.routes().is_empty());
        for g4 in [0_u32, 0x0A00_0001, 0xE000_0001, 0xE000_00FB, 0xEF01_0203] {
            assert!(!iface.has_group4(g4));
        }
        for g6 in [
            0_u128,
            1,
            0xFF02_0000_0000_0000_0000_0000_0000_0001,
            0xFF02_0000_0000_0000_0000_0000_0000_00FB,
        ] {
            assert!(!iface.has_group6(g6));
        }
    }
}

/// A group is held from when it is joined until it is left, and no address that cannot be joined is.
#[test]
fn multicast_groups_are_held_until_they_are_left() {
    for (medium, address) in [
        (Medium::Ethernet, Some([2, 0, 0, 0, 0, 1])),
        (Medium::Ip, None),
    ] {
        let mut iface = iface(medium, address);
        // Join and leave IPv4 multicast groups.
        let g4a = 0xE000_00FB_u32;
        let g4b = 0xEF01_0203_u32;
        let g4_bad = 0xE000_0001_u32;
        assert!(iface.join_group4(g4a));
        assert!(iface.has_group4(g4a));
        assert!(!iface.has_group4(g4b));
        assert!(iface.join_group4(g4a));
        assert!(iface.has_group4(g4a));
        assert!(!iface.join_group4(g4_bad));
        assert!(!iface.has_group4(g4_bad));
        assert!(iface.has_group4(g4a));
        assert!(iface.join_group4(g4b));
        assert!(iface.has_group4(g4a));
        assert!(iface.has_group4(g4b));
        assert!(!iface.leave_group4(g4_bad));
        assert!(iface.has_group4(g4a));
        assert!(iface.has_group4(g4b));
        assert!(iface.leave_group4(g4a));
        assert!(!iface.has_group4(g4a));
        assert!(iface.has_group4(g4b));
        assert!(!iface.leave_group4(g4a));
        assert!(!iface.has_group4(g4a));
        assert!(iface.has_group4(g4b));

        // Join and leave IPv6 multicast groups.
        let g6a = 0xFF02_0000_0000_0000_0000_0000_0000_00FB_u128;
        let g6b = 0xFF02_0000_0000_0000_0000_0000_0000_00FC_u128;
        let g6_bad = 0xFF02_0000_0000_0000_0000_0000_0000_0001_u128;
        assert!(iface.join_group6(g6a));
        assert!(iface.has_group6(g6a));
        assert!(!iface.has_group6(g6b));
        assert!(!iface.join_group6(g6_bad));
        assert!(!iface.has_group6(g6_bad));
        assert!(iface.join_group6(g6b));
        assert!(iface.has_group6(g6a));
        assert!(iface.has_group6(g6b));
        assert!(iface.leave_group6(g6a));
        assert!(!iface.has_group6(g6a));
        assert!(iface.has_group6(g6b));
        assert!(!iface.leave_group6(g6a));
        assert!(iface.has_group6(g6b));
    }
}

/// Every remaining setter on the interface keeps the parts of `GivenOf` it does not change, and
/// updates only the part it sets when accepted.
#[test]
fn remaining_interface_setters_keep_and_update_given_state() {
    for (medium, address) in [
        (Medium::Ethernet, Some([2, 0, 0, 0, 0, 1])),
        (Medium::Ip, None),
    ] {
        let mut iface = iface(medium, address);
        let cidr1 = Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap();
        let cidr2 = Cidr::new(Address::V4([10, 0, 0, 2]), 24).unwrap();
        let bad_cidr = Cidr::new(Address::V4([224, 0, 0, 1]), 24).unwrap();
        let route = GivenRoute {
            cidr: Cidr::ANY_V4,
            via_router: Address::V4([10, 0, 0, 254]),
            preferred_until: None,
            expires_at: None,
        };

        let mut sockets = fresh_sockets();
        assert!(iface.set_routes(&[route]));
        assert!(iface.set_ip_addrs(&[cidr1], &mut sockets));
        assert_eq!(iface.ip_addrs(), [cidr1]);
        assert!(one_route(iface.routes(), &route));

        let g4 = 0xEF01_0203_u32;
        let g6 = 0xFF02_0000_0000_0000_0000_0000_0000_00FC_u128;
        assert!(iface.join_group4(g4));
        assert!(iface.join_group6(g6));
        let keeps = |iface: &Iface, cidr: Cidr| {
            assert_eq!(iface.ip_addrs(), [cidr]);
            assert!(one_route(iface.routes(), &route));
            assert!(iface.has_group4(g4));
            assert!(iface.has_group6(g6));
        };

        // set_ip_addrs keeps routes and joined groups, updates ip_addrs only when accepted.
        assert!(!iface.set_ip_addrs(&[bad_cidr], &mut sockets));
        keeps(&iface, cidr1);

        assert!(!iface.set_ip_addrs(&[cidr1; 9], &mut sockets));
        keeps(&iface, cidr1);

        assert!(iface.set_ip_addrs(&[cidr2], &mut sockets));
        keeps(&iface, cidr2);

        // set_any_ip, set_reassembly_timeout, set_hardware_addr keep given lists and groups.
        iface.set_any_ip(true, &mut sockets);
        assert!(iface.any_ip());
        keeps(&iface, cidr2);

        assert!(iface.set_reassembly_timeout(Duration::from_secs(20)));
        assert!(!iface.set_reassembly_timeout(Duration::from_micros(0)));
        keeps(&iface, cidr2);

        let _ = iface.set_hardware_addr(Some([2, 0, 0, 0, 0, 9]));
        let _ = iface.set_hardware_addr(None);
        keeps(&iface, cidr2);
    }
}

const TCP_BUF: usize = 512;
const TCP_RUNS: usize = 8;
const SOCKET_ROWS: usize = 2;
const UDP_QUEUED: usize = 2;

struct FixedMem;

impl TcpLayerMemory for FixedMem {
    type Buffer = [u8; TCP_BUF];
    type Runs = [Run; TCP_RUNS];
    type Rows = [Conn<[u8; TCP_BUF], [Run; TCP_RUNS]>; SOCKET_ROWS];
    type Owed = [Owed; 1];
}

impl TcpMemory for FixedMem {
    type Entries = [TcpEntry; SOCKET_ROWS];
}

impl UdpLayerMemory for FixedMem {
    type Meta = [Meta; UDP_QUEUED];
    type Payload = [u8; MIN_RECEIVE_BUFFER];
    type Rows = [Socket<[Meta; UDP_QUEUED], [u8; MIN_RECEIVE_BUFFER]>; SOCKET_ROWS];
    type Addresses = Addresses;
    const BOOTSTRAP: Bootstrap = Bootstrap::Off;
}

impl UdpMemory for FixedMem {
    type Entries = [UdpEntry; SOCKET_ROWS];
    fn set_addresses(held: &mut Addresses, addresses: Addresses) {
        *held = addresses;
    }
}

const fn udp_row() -> Socket<[Meta; UDP_QUEUED], [u8; MIN_RECEIVE_BUFFER]> {
    Socket {
        port: 0,
        waiting: 0,
        address: None,
        checked4: SourceCheck::Unchecked,
        checked6: SourceCheck::Unchecked,
        remote: None,
        bootstrap: Bootstrap::Off,
        rx: Queue::new([Meta::EMPTY; UDP_QUEUED], [0; MIN_RECEIVE_BUFFER]),
        tx: Queue::new([Meta::EMPTY; UDP_QUEUED], [0; MIN_RECEIVE_BUFFER]),
    }
}

fn fresh_sockets() -> SocketSet<FixedMem, FixedMem> {
    let tcp_cfg = TcpConfig {
        connections: SOCKET_ROWS,
        resets: 1,
    };
    let row = || {
        Conn::closed_with_flight(
            [0; TCP_BUF],
            [0; TCP_BUF],
            [Run::EMPTY; TCP_RUNS],
            [Run::EMPTY; TCP_RUNS],
            [Run::EMPTY; TCP_RUNS],
        )
    };
    let tcp = Tcp::new(
        &tcp_cfg,
        TcpArenas {
            rows: [row(), row()],
            owed: [NO_RESET],
        },
        [7; 32],
    )
    .expect("TCP arenas fit");
    let udp_cfg = UdpConfig {
        sockets: SOCKET_ROWS,
    };
    let udp_host = HostConfig {
        source4: 0,
        source6: 0,
        size4_max: usize::MAX,
        size6_max: usize::MAX,
        ephemeral_key: [4; 32],
    };
    let udp = Udp::new(
        &udp_cfg,
        &udp_host,
        UdpArenas {
            rows: [udp_row(), udp_row()],
            addresses: Addresses::NONE,
        },
    )
    .expect("UDP arenas fit");
    SocketSet::new(
        1,
        (tcp, [TcpEntry::EMPTY; SOCKET_ROWS]),
        (udp, [UdpEntry::EMPTY; SOCKET_ROWS]),
    )
    .expect("fresh socket set builds")
}

/// `learn_neighbour4`, and a list of addresses given again, keep the interface's settings and
/// the live sockets' handles, options and pending state.
#[test]
fn learn_neighbour4_and_the_same_addresses_keep_interface_and_sockets() {
    for (medium, address) in [
        (Medium::Ethernet, Some([2, 0, 0, 0, 0, 1])),
        (Medium::Ip, None),
    ] {
        let mut iface = iface(medium, address);
        let mut sockets = fresh_sockets();
        let cidr = Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap();
        assert!(iface.set_ip_addrs(&[cidr], &mut sockets));
        assert!(iface.join_group4(0xE000_00FB));
        let h_tcp = sockets.add_tcp(&TCP).expect("tcp slot free");
        let h_udp = sockets.add_udp(&UDP).expect("udp slot free");
        iface
            .bind_udp(
                &mut sockets,
                h_udp,
                ListenEndpoint {
                    address: None,
                    port: 4000,
                },
            )
            .expect("udp bind");

        let before = held(&iface);
        iface.learn_neighbour4(
            &mut sockets,
            u32::from_be_bytes([10, 0, 0, 2]),
            [2, 0, 0, 0, 0, 2],
        );
        assert_eq!(held(&iface), before);
        assert_eq!(iface.ip_addrs(), [cidr]);
        assert!(iface.has_group4(0xE000_00FB));
        assert!(sockets.tcp().options(h_tcp).is_ok());
        assert!(sockets.udp().options(h_udp).is_ok());
        assert_eq!(sockets.udp_mut().take_error(h_udp), Ok(None));

        assert!(iface.set_ip_addrs(&[cidr], &mut sockets));
        assert_eq!(held(&iface), before);
        assert_eq!(iface.ip_addrs(), [cidr]);
        assert!(iface.has_group4(0xE000_00FB));
        assert!(sockets.tcp().options(h_tcp).is_ok());
        assert!(sockets.udp().options(h_udp).is_ok());
        assert_eq!(sockets.udp_mut().take_error(h_udp), Ok(None));

        // The room lent to the program stands too.
        let to = UdpTo {
            remote: Endpoint {
                address: Address::V4([10, 0, 0, 2]),
                port: 5000,
            },
            local: None,
        };
        assert!(sockets.udp_mut().send_room(&iface, h_udp, 4, &to).is_ok());
        assert!(iface.set_ip_addrs(&[cidr], &mut sockets));
        assert!(sockets.udp_mut().send_written(&iface, h_udp).is_ok());
    }
}

/// A bare IP link tests no address, so an IPv6 address is the host's from the call that gives it.
#[test]
fn an_ipv6_address_on_a_bare_ip_link_is_held_from_the_call() {
    let mut iface = iface(Medium::Ip, None);
    let mut sockets = fresh_sockets();
    let address = Address::v6(0xfd00 << 112 | 1);
    assert!(iface.set_ip_addrs(&[Cidr::new(address, 64).unwrap()], &mut sockets));
    let socket = sockets.add_udp(&UDP).expect("a free row");
    let local = ListenEndpoint {
        address: Some(address),
        port: 53,
    };
    assert_eq!(iface.bind_udp(&mut sockets, socket, local), Ok(()));
}

/// A SYN waits for the link address of 10.0.0.200. New addresses take that remote off the link, and the router for it is
/// known, so the SYN can go now.
#[test]
fn poll_at_says_now_after_new_addresses() {
    let mut iface = iface(Medium::Ethernet, Some([2, 0, 0, 0, 0, 1]));
    let mut sockets = fresh_sockets();
    let mut wire = Wire {
        medium: Medium::Ethernet,
        frame: Vec::new(),
    };
    let four = |host| Address::V4([10, 0, 0, host]);
    let own = |prefix_len| Cidr::new(four(1), prefix_len).unwrap();
    assert!(iface.set_ip_addrs(&[own(24)], &mut sockets));
    assert!(iface.set_routes(&[GivenRoute {
        cidr: Cidr::ANY_V4,
        via_router: four(3),
        preferred_until: None,
        expires_at: None,
    }]));
    let now = Instant::from_millis(7);
    iface.poll(now, &mut wire, &mut sockets);
    iface.learn_neighbour4(&mut sockets, 0x0A00_0003, [2, 0, 0, 0, 0, 3]);
    let stream = sockets.add_tcp(&TCP).expect("a free row");
    let to = Endpoint {
        address: four(200),
        port: 80,
    };
    let from = ListenEndpoint {
        address: None,
        port: 49152,
    };
    sockets
        .tcp_mut()
        .connect(stream, &mut iface, to, from)
        .expect("connects");
    iface.poll(now, &mut wire, &mut sockets);
    assert_eq!(wire.frame[12..14], [8, 6], "the SYN waits for ARP");
    assert!(iface.poll_at(now, &sockets).is_some_and(|due| due > now));

    assert!(iface.set_ip_addrs(&[own(25)], &mut sockets));
    let due = iface.poll_at(now, &sockets);
    iface.poll(now, &mut wire, &mut sockets);
    assert_eq!(wire.frame[12..14], [8, 0], "the SYN goes at {now:?}");
    assert_eq!(due, Some(now));
}

/// A SYN has gone and its timer runs: the next poll is due when it was, whether the same addresses are given again or others.
#[test]
fn new_addresses_leave_a_timer_at_its_time() {
    let mut iface = iface(Medium::Ip, None);
    let mut sockets = fresh_sockets();
    let mut wire = Wire {
        medium: Medium::Ip,
        frame: Vec::new(),
    };
    let own = |host| Cidr::new(Address::V4([10, 0, 0, host]), 24).unwrap();
    assert!(iface.set_ip_addrs(&[own(1)], &mut sockets));
    let stream = sockets.add_tcp(&TCP).expect("a free row");
    let to = Endpoint {
        address: Address::V4([10, 0, 0, 200]),
        port: 80,
    };
    let from = ListenEndpoint {
        address: None,
        port: 49152,
    };
    sockets
        .tcp_mut()
        .connect(stream, &mut iface, to, from)
        .expect("connects");
    let sent = Instant::from_millis(20);
    iface.poll(sent, &mut wire, &mut sockets);
    let timer = iface.poll_at(sent, &sockets);
    assert!(timer.is_some_and(|due| due > sent));

    assert!(iface.set_ip_addrs(&[own(1)], &mut sockets));
    assert_eq!(iface.poll_at(sent, &sockets), timer);
    assert!(iface.set_ip_addrs(&[own(1), own(2)], &mut sockets));
    assert_eq!(iface.poll_at(sent, &sockets), timer);
}

/// The clock of an interface may start below zero, and new addresses do not move it.
#[test]
fn new_addresses_leave_a_clock_below_zero() {
    let start = Instant::from_micros(-5);
    let mut iface = iface_from(Medium::Ip, None, start);
    let own = Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap();
    assert!(iface.set_ip_addrs(&[own], &mut fresh_sockets()));
    assert_eq!(iface.now(), start);
}

struct Line {
    rx: Vec<Vec<u8>>,
    tx: Vec<Vec<u8>>,
    frame: Vec<u8>,
    held: Vec<u8>,
}

impl Line {
    /// The flags, the number and the acknowledgment of each packet sent since the last look.
    fn sent(&mut self) -> Vec<(u8, u32, u32)> {
        core::mem::take(&mut self.tx)
            .iter()
            .map(|p| {
                (
                    p[33],
                    u32::from_be_bytes(p[24..28].try_into().unwrap()),
                    u32::from_be_bytes(p[28..32].try_into().unwrap()),
                )
            })
            .collect()
    }
}

impl Device for Line {
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            loopback: false,
        }
    }
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        if self.rx.is_empty() {
            return None;
        }
        self.held = self.rx.remove(0);
        Some(&self.held)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        self.tx.push(core::mem::take(&mut self.frame));
    }
}

fn sum16(octets: &[u8]) -> u16 {
    let mut total = 0u32;
    for pair in octets.chunks(2) {
        total += u32::from(u16::from_be_bytes([pair[0], pair[1]]));
    }
    while total > 0xFFFF {
        total = (total & 0xFFFF) + (total >> 16);
    }
    !(total as u16)
}

fn bare(from: u8, sport: u16, to: u8, dport: u16, seq: u32, ack: u32, flags: u8) -> Vec<u8> {
    let mut p = vec![
        0x45, 0, 0, 40, 0, 0, 0x40, 0, 64, 6, 0, 0, 10, 0, 0, from, 10, 0, 0, to,
    ];
    let check = sum16(&p);
    p[10..12].copy_from_slice(&check.to_be_bytes());
    let mut tcp = Vec::new();
    tcp.extend(sport.to_be_bytes());
    tcp.extend(dport.to_be_bytes());
    tcp.extend(seq.to_be_bytes());
    tcp.extend(ack.to_be_bytes());
    tcp.extend([0x50, flags, 0x10, 0, 0, 0, 0, 0]);
    let mut pseudo = vec![10, 0, 0, from, 10, 0, 0, to, 0, 6, 0, 20];
    pseudo.extend(&tcp);
    let check = sum16(&pseudo);
    tcp[16..18].copy_from_slice(&check.to_be_bytes());
    p.extend(tcp);
    p
}

/// A host at 10.0.0.1 with a listener on port 4000 whose row took a SYN (number 1000) from 10.0.0.2 port 80 and
/// answered it: the interface, the sockets, the line, the listener, its row and the number of the SYN,ACK.
fn half_open() -> (
    Iface,
    SocketSet<FixedMem, FixedMem>,
    Line,
    Listening,
    TcpHandle,
    u32,
) {
    let mut iface = iface(Medium::Ip, None);
    let mut sockets = fresh_sockets();
    assert!(iface.set_ip_addrs(
        &[Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap()],
        &mut sockets
    ));
    let mut line = Line {
        rx: Vec::new(),
        tx: Vec::new(),
        frame: Vec::new(),
        held: Vec::new(),
    };
    let mut listener = sockets
        .listen(4000.into(), 1, &TCP, &TcpOptions::new())
        .unwrap();
    assert_eq!(sockets.accept(&mut listener), Ok(None));
    let h = sockets.tcp_at(0).unwrap();
    line.rx.push(bare(2, 80, 1, 4000, 1000, 0, 2));
    iface.poll(Instant::from_millis(9), &mut line, &mut sockets);
    let [(18, number, 1001)] = line.sent()[..] else {
        panic!("the row answers the SYN");
    };
    assert_eq!(sockets.tcp().status(h).unwrap().state, State::SynReceived);
    (iface, sockets, line, listener, h, number)
}

/// The state of the row `listener` takes a client on.
fn state(sockets: &SocketSet<FixedMem, FixedMem>, listener: &Listening) -> State {
    sockets
        .tcp()
        .listener_status(listener)
        .unwrap()
        .expect("a row")
        .state
}

/// `accept` gives a connection whose handshake is done, in ESTABLISHED.
#[test]
fn accept_gives_a_row_whose_handshake_is_done() {
    let (mut iface, mut sockets, mut line, mut listener, h, number) = half_open();
    assert_eq!(sockets.accept(&mut listener), Ok(None));
    line.rx
        .push(bare(2, 80, 1, 4000, 1001, number.wrapping_add(1), 16));
    iface.poll(Instant::from_millis(10), &mut line, &mut sockets);
    assert_eq!(sockets.tcp().status(h).unwrap().state, State::Established);
    assert_eq!(sockets.accept(&mut listener), Ok(Some(h)));
    assert_eq!(state(&sockets, &listener), State::Listen);
}

/// The program gives CLOSE on a listening row in SYN-RECEIVED (RFC 9293 3.10.4: the FIN goes and the row enters
/// FIN-WAIT-1). The handshake is not over: the row sends its SYN,ACK again. `accept` does not give the row, before the
/// FIN has gone or after, until the other end acknowledges the SYN. Then it gives it, in FIN-WAIT-1, and the row goes
/// on as a closed connection does: no SYN,ACK again, FIN-WAIT-2 when its FIN is acknowledged.
#[test]
fn accept_gives_no_row_closed_in_syn_received_before_its_syn_is_acknowledged() {
    let (mut iface, mut sockets, mut line, mut listener, h, number) = half_open();
    sockets.tcp_mut().close(h).unwrap();
    assert_eq!(sockets.accept(&mut listener), Ok(None), "before the FIN");
    iface.poll(Instant::from_millis(10), &mut line, &mut sockets);
    assert_eq!(line.sent(), [(17, number.wrapping_add(1), 1001)]);
    assert_eq!(sockets.tcp().status(h).unwrap().state, State::FinWait1);
    assert_eq!(sockets.accept(&mut listener), Ok(None), "after the FIN");
    assert_eq!(state(&sockets, &listener), State::FinWait1);
    iface.poll(Instant::from_millis(1500), &mut line, &mut sockets);
    assert!(
        line.sent().contains(&(18, number, 1001)),
        "the SYN,ACK goes again"
    );
    assert_eq!(
        sockets.accept(&mut listener),
        Ok(None),
        "the SYN is not acknowledged"
    );

    line.rx
        .push(bare(2, 80, 1, 4000, 1001, number.wrapping_add(1), 16));
    iface.poll(Instant::from_millis(1600), &mut line, &mut sockets);
    assert_eq!(sockets.tcp().status(h).unwrap().state, State::FinWait1);
    assert_eq!(sockets.accept(&mut listener), Ok(Some(h)));
    assert_eq!(state(&sockets, &listener), State::Listen);
    for ms in [4000, 9000] {
        iface.poll(Instant::from_millis(ms), &mut line, &mut sockets);
        assert!(
            line.sent().iter().all(|p| p.0 & 2 == 0),
            "no SYN after its ACK"
        );
    }
    line.rx
        .push(bare(2, 80, 1, 4000, 1001, number.wrapping_add(2), 16));
    iface.poll(Instant::from_millis(9100), &mut line, &mut sockets);
    assert_eq!(sockets.tcp().status(h).unwrap().state, State::FinWait2);
}
