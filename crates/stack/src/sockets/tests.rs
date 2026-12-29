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

extern crate std;

use self::std::vec::Vec;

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

const LISTENER6: u128 = 0xfd00 << 112 | 1;
const PORT: u16 = 80;
const PEER_PORT: u16 = 50_000;

struct NeighbourWire {
    incoming: Option<Vec<u8>>,
    outgoing: Vec<Vec<u8>>,
    frame: Vec<u8>,
}

impl Device for NeighbourWire {
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ethernet,
            max_transmission_unit: 1514,
            loopback: false,
        }
    }

    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.incoming.as_deref()
    }

    fn release(&mut self) {
        self.incoming = None;
    }

    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame.resize(len, 0);
        Some(&mut self.frame)
    }

    fn send(&mut self) {
        self.outgoing.push(core::mem::take(&mut self.frame));
    }
}

fn peer6(peer: u8) -> u128 {
    (LISTENER6 & !0xff) | u128::from(peer)
}

fn peer_frame(peer: u8, protocol: u8, hop_limit: u8, payload: &[u8]) -> Vec<u8> {
    let mut frame = Vec::new();
    frame.extend([2, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, peer, 0x86, 0xdd]);
    frame.extend([0x60, 0, 0, 0]);
    frame.extend(u16::try_from(payload.len()).unwrap().to_be_bytes());
    frame.extend([protocol, hop_limit]);
    frame.extend(peer6(peer).to_be_bytes());
    frame.extend(LISTENER6.to_be_bytes());
    frame.extend_from_slice(payload);
    frame
}

fn peer_segment(peer: u8, flags: u8, sequence: u32, acknowledgment: u32) -> Vec<u8> {
    use fictionet_proto_tcp::segment::{Network, Outgoing, Summary, write};

    let mut segment = [0; 20];
    assert!(write(
        &Network::V6 {
            source: peer6(peer),
            destination: LISTENER6,
        },
        &Outgoing {
            source_port: PEER_PORT,
            destination_port: PORT,
            sequence,
            acknowledgment,
            flags,
            window: 4096,
            urgent: 0,
            options: Summary::absent(),
        },
        &[],
        20,
        &mut segment,
    ));
    peer_frame(peer, 6, 64, &segment)
}

fn neighbour_answer(peer: u8) -> Vec<u8> {
    let mut message = [0; 32];
    message[0] = 136;
    message[4] = 0x60;
    message[8..24].copy_from_slice(&peer6(peer).to_be_bytes());
    message[24..].copy_from_slice(&[2, 1, 2, 0, 0, 0, 0, peer]);
    let mut frame = peer_frame(peer, 58, 255, &message);
    let mut total = 32 + 58;
    for pair in frame[22..].as_chunks::<2>().0 {
        total += u32::from(u16::from_be_bytes(*pair));
    }
    while total > 0xffff {
        total = (total & 0xffff) + (total >> 16);
    }
    frame[56..58].copy_from_slice(&(!u16::try_from(total).unwrap()).to_be_bytes());
    frame
}

fn connect_next(
    iface: &mut InterfaceOf<OwnedLink<Global>, REASSEMBLY, MESSAGES>,
    ms: i64,
    wire: &mut NeighbourWire,
    sockets: &mut SocketSet<Rows<1>, UdpRows<0>>,
    socket: TcpHandle,
) {
    use super::State;

    let now = Instant::from_millis(ms);
    let start = wire.outgoing.len();
    wire.incoming = Some(peer_segment(3, 2, 200, 0));
    iface.poll(now, wire, sockets);
    let status = sockets.tcp().status(socket).unwrap();
    assert_eq!(status.state, State::SynReceived);
    assert_eq!(
        status.remote,
        Some(Endpoint::new(Address::v6(peer6(3)), PEER_PORT))
    );
    wire.incoming = Some(neighbour_answer(3));
    iface.poll(now, wire, sockets);
    let syn_ack = wire.outgoing[start..]
        .iter()
        .find(|frame| frame[20] == 6 && frame[67] & 0x12 == 0x12)
        .expect("the second peer's SYN-ACK");
    let seq = u32::from_be_bytes(syn_ack[58..62].try_into().unwrap());
    wire.incoming = Some(peer_segment(3, 16, 201, seq.wrapping_add(1)));
    iface.poll(now, wire, sockets);
    assert_eq!(
        sockets.tcp().status(socket).unwrap().state,
        State::Established
    );
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LookupCase {
    StillWaiting,
    Listener,
    PeerAfterFailure,
    PeerBeforeFailure,
}

fn lookup_listener() -> (
    InterfaceOf<OwnedLink<Global>, REASSEMBLY, MESSAGES>,
    NeighbourWire,
    SocketSet<Rows<1>, UdpRows<0>>,
    TcpHandle,
) {
    use super::State;

    let mut wire = NeighbourWire {
        incoming: None,
        outgoing: Vec::new(),
        frame: Vec::new(),
    };
    let mut sockets = set::<1, 0>();
    let sources = fictionet_layer_link::Sources {
        nd: NdSource::new([1; 32]),
        dad: DadSource::new([2; 32]),
    };
    let mut iface = InterfaceOf::<OwnedLink<Global>, REASSEMBLY, MESSAGES>::new(
        crate::host_arenas(),
        Some([2, 0, 0, 0, 0, 1]),
        sources,
        PortSource::new([3; 32]),
        fictionet_core::Ipv4IdKey::new([4; 32]),
        &mut wire,
        Instant::from_millis(0),
    )
    .unwrap();
    let own = Address::v6(LISTENER6);
    assert!(iface.set_ip_addrs(&[Cidr::new(own, 64).unwrap()], &mut sockets));
    let socket = sockets.add_tcp().unwrap();
    let local = ListenEndpoint {
        address: Some(own),
        port: PORT,
    };
    sockets.tcp_mut().listen(socket, local).unwrap();
    for ms in (0..5000).step_by(100) {
        iface.poll(Instant::from_millis(ms), &mut wire, &mut sockets);
    }
    assert_eq!(sockets.tcp().status(socket).unwrap().state, State::Listen);
    wire.outgoing.clear();

    (iface, wire, sockets, socket)
}

fn lookup_error_after_reset(
    case: LookupCase,
) -> Option<fictionet_interface_datagrams::IcmpMessage> {
    use super::State;

    let (mut iface, mut wire, mut sockets, socket) = lookup_listener();
    wire.incoming = Some(peer_segment(2, 2, 100, 0));
    iface.poll(Instant::from_millis(5000), &mut wire, &mut sockets);
    assert_eq!(
        sockets.tcp().status(socket).unwrap().state,
        State::SynReceived
    );
    assert_eq!(sockets.tcp_mut().take_icmp_error(socket), Ok(None));
    assert!(wire.outgoing.iter().all(|frame| frame[20] != 6));

    if case != LookupCase::StillWaiting {
        wire.incoming = Some(peer_segment(2, 4, 101, 0));
        iface.poll(Instant::from_millis(5001), &mut wire, &mut sockets);
        assert_eq!(sockets.tcp().status(socket).unwrap().state, State::Listen);
        assert_eq!(sockets.tcp_mut().take_icmp_error(socket), Ok(None));
    }

    for ms in [6000, 7000] {
        iface.poll(Instant::from_millis(ms), &mut wire, &mut sockets);
    }
    if case == LookupCase::PeerBeforeFailure {
        connect_next(&mut iface, 7500, &mut wire, &mut sockets, socket);
    }
    iface.poll(Instant::from_millis(8000), &mut wire, &mut sockets);
    let solicitations = wire.outgoing.iter().filter(|frame| {
        frame.len() >= 78
            && frame[20] == 58
            && frame[54] == 135
            && frame[62..78] == peer6(2).to_be_bytes()
    });
    assert_eq!(
        solicitations.count(),
        3,
        "peer 2 uses all three solicitations"
    );
    if case == LookupCase::PeerAfterFailure {
        connect_next(&mut iface, 8001, &mut wire, &mut sockets, socket);
    }
    let error = sockets.tcp_mut().take_icmp_error(socket).unwrap();
    if case == LookupCase::Listener {
        connect_next(&mut iface, 8001, &mut wire, &mut sockets, socket);
        assert_eq!(sockets.tcp_mut().take_icmp_error(socket), Ok(None));
    }
    error
}

#[test]
fn a_failed_ipv6_lookup_of_a_reset_handshake_does_not_follow_the_socket() {
    use fictionet_interface_datagrams::IcmpMessage;

    let cases = [
        LookupCase::StillWaiting,
        LookupCase::Listener,
        LookupCase::PeerAfterFailure,
        LookupCase::PeerBeforeFailure,
    ];
    let observed = cases.map(lookup_error_after_reset);
    assert_eq!(
        observed,
        [Some(IcmpMessage::ADDRESS_UNREACHABLE6), None, None, None],
        "errors for the still-waiting control, listener, next peer after failure, and next peer before failure"
    );
}
