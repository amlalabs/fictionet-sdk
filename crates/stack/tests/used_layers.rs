//! A set takes only layers nothing uses. Every entry of a new set is free,
//! so a layer that already holds a connection, a bound port or something
//! waiting to go would have it with no handle to reach it, no wake to send
//! it, and a row the set hands out as free. The layers are used before the
//! set through the calls the stack itself makes on them. Each case runs on
//! heap and on fixed memory. Nor does it take capacities other than those the
//! layers were made with.

#[path = "../benches/direct/flow.rs"]
#[allow(
    missing_docs,
    clippy::missing_errors_doc,
    clippy::missing_panics_doc,
    clippy::must_use_candidate,
    reason = "the benchmark's file, public here only so that its unused calls are no dead code"
)]
pub mod flow;
#[path = "../benches/direct/flow_ends.rs"]
#[allow(
    missing_docs,
    clippy::must_use_candidate,
    reason = "the benchmark's file, public here only so that its unused calls are no dead code"
)]
pub mod flow_ends;

use fictionet_block::{Block, Boxed};
use fictionet_core::layer::{Layer, Pulled, Rows, Takes};
use fictionet_core::{Address, Cidr, CookieKey, DadSource, Endpoint, NdSource, PortSource};
use fictionet_interface_datagrams::{
    Datagram, DatagramDelivery, DatagramEndpoints, SendRefusal, Specific, Up, Upward,
};
use fictionet_interface_datagrams_with_ports::{BindOutcome, BindRequest, SendRequest, ToUdp};
use fictionet_interface_packets::LinkCast;
use fictionet_interface_streams::tcp::{TcpName, TcpState};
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
    ConnectError, Full, ListenEndpoint, ListenError, NewError, RecvError, SocketSet, State,
    TcpBuffers, TcpEntry, TcpHandle, TcpMemory, UdpBuffers, UdpEntry, UdpMemory,
};
use fictionet_stack::time::Instant;
use flow::{Flow, open_active, open_passive, state};
use std::alloc::Global;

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

const BUF: usize = 512;
const RUNS: usize = 8;
const ROWS: usize = 2;
const PORTS: usize = 2;
const QUEUED: usize = 2;

const HERE: [u8; 4] = [10, 0, 0, 1];
const PEER: [u8; 4] = [10, 0, 0, 2];

/// Memory both layers can be made on.
trait Made: TcpMemory + UdpMemory {
    fn tcp() -> Tcp<Self>;
    fn tcp_entries() -> <Self as TcpMemory>::Entries;
    fn udp() -> Udp<Self>;
    fn udp_entries() -> <Self as UdpMemory>::Entries;
}

const TCP_CONFIG: TcpConfig = TcpConfig {
    connections: ROWS,
    resets: 1,
};
const UDP_CONFIG: UdpConfig = UdpConfig { sockets: PORTS };
const UDP_HOST: HostConfig = HostConfig {
    source4: u32::from_be_bytes(HERE),
    source6: 0,
    size4_max: 1480,
    size6_max: 1460,
    ephemeral_key: [3; 32],
};

const fn unbound<M: AsRef<[Meta]> + AsMut<[Meta]>, P: AsRef<[u8]> + AsMut<[u8]>>(
    rx: Queue<M, P>,
    tx: Queue<M, P>,
) -> Socket<M, P> {
    Socket {
        port: 0,
        waiting: 0,
        address: None,
        checked4: SourceCheck::Unchecked,
        checked6: SourceCheck::Unchecked,
        remote: None,
        bootstrap: Bootstrap::Off,
        rx,
        tx,
    }
}

struct Heap;
impl TcpLayerMemory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}
impl TcpMemory for Heap {
    type Entries = Vec<TcpEntry>;
}
impl UdpLayerMemory for Heap {
    type Meta = Vec<Meta>;
    type Payload = Vec<u8>;
    type Rows = Vec<Socket<Vec<Meta>, Vec<u8>>>;
    type Addresses = Addresses;
    const BOOTSTRAP: Bootstrap = Bootstrap::Off;
}
impl UdpMemory for Heap {
    type Entries = Vec<UdpEntry>;
    fn set_addresses(held: &mut Addresses, addresses: Addresses) {
        *held = addresses;
    }
}
impl Made for Heap {
    fn tcp() -> Tcp<Self> {
        let row = || {
            Conn::closed_with_flight(
                vec![0; BUF],
                vec![0; BUF],
                vec![Run::EMPTY; RUNS],
                vec![Run::EMPTY; RUNS],
                vec![Run::EMPTY; RUNS],
            )
        };
        let arenas = TcpArenas {
            rows: vec![row(), row()],
            owed: vec![NO_RESET],
        };
        Tcp::new(&TCP_CONFIG, arenas, [7; 32]).expect("the arenas fit")
    }
    fn tcp_entries() -> Vec<TcpEntry> {
        vec![TcpEntry::EMPTY; ROWS]
    }
    fn udp() -> Udp<Self> {
        let queue = || Queue::new(vec![Meta::EMPTY; QUEUED], vec![0; MIN_RECEIVE_BUFFER]);
        let arenas = UdpArenas {
            rows: vec![unbound(queue(), queue()), unbound(queue(), queue())],
            addresses: Addresses::NONE,
        };
        Udp::new(&UDP_CONFIG, &UDP_HOST, arenas).expect("the arenas fit")
    }
    fn udp_entries() -> Vec<UdpEntry> {
        vec![UdpEntry::EMPTY; PORTS]
    }
}

struct Fixed;
impl TcpLayerMemory for Fixed {
    type Buffer = [u8; BUF];
    type Runs = [Run; RUNS];
    type Rows = [Conn<[u8; BUF], [Run; RUNS]>; ROWS];
    type Owed = [Owed; 1];
}
impl TcpMemory for Fixed {
    type Entries = [TcpEntry; ROWS];
}
impl UdpLayerMemory for Fixed {
    type Meta = [Meta; QUEUED];
    type Payload = [u8; MIN_RECEIVE_BUFFER];
    type Rows = [Socket<[Meta; QUEUED], [u8; MIN_RECEIVE_BUFFER]>; PORTS];
    type Addresses = Addresses;
    const BOOTSTRAP: Bootstrap = Bootstrap::Off;
}
impl UdpMemory for Fixed {
    type Entries = [UdpEntry; PORTS];
    fn set_addresses(held: &mut Addresses, addresses: Addresses) {
        *held = addresses;
    }
}
impl Made for Fixed {
    fn tcp() -> Tcp<Self> {
        let row = || {
            Conn::closed_with_flight(
                [0; BUF],
                [0; BUF],
                [Run::EMPTY; RUNS],
                [Run::EMPTY; RUNS],
                [Run::EMPTY; RUNS],
            )
        };
        let arenas = TcpArenas {
            rows: [row(), row()],
            owed: [NO_RESET],
        };
        Tcp::new(&TCP_CONFIG, arenas, [7; 32]).expect("the arenas fit")
    }
    fn tcp_entries() -> [TcpEntry; ROWS] {
        [TcpEntry::EMPTY; ROWS]
    }
    fn udp() -> Udp<Self> {
        let queue = || Queue::new([Meta::EMPTY; QUEUED], [0; MIN_RECEIVE_BUFFER]);
        let arenas = UdpArenas {
            rows: [unbound(queue(), queue()), unbound(queue(), queue())],
            addresses: Addresses::NONE,
        };
        Udp::new(&UDP_CONFIG, &UDP_HOST, arenas).expect("the arenas fit")
    }
    fn udp_entries() -> [UdpEntry; PORTS] {
        [UdpEntry::EMPTY; PORTS]
    }
}

const TCP: TcpBuffers = TcpBuffers::new()
    .receive_bytes(BUF)
    .send_bytes(BUF)
    .early_runs(RUNS);
const UDP: UdpBuffers = UdpBuffers::new()
    .datagrams(QUEUED)
    .bytes(MIN_RECEIVE_BUFFER);

fn set<M: Made>(tcp: Tcp<M>, udp: Udp<M>) -> Result<SocketSet<M, M>, NewError> {
    SocketSet::new(1, (tcp, M::tcp_entries()), (udp, M::udp_entries()))
}

/// A device on a bare IP link that takes what it is given and brings the
/// packet put in `bring`.
struct Wire {
    frame: Vec<u8>,
    sent: usize,
    bring: Option<Vec<u8>>,
    brought: Vec<u8>,
}
impl Wire {
    const fn new() -> Self {
        Self {
            frame: Vec::new(),
            sent: 0,
            bring: None,
            brought: Vec::new(),
        }
    }
}
impl Device for Wire {
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            loopback: false,
        }
    }
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.brought = self.bring.take()?;
        Some(&self.brought)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        self.sent += 1;
    }
}

type Iface =
    InterfaceOf<fictionet_layer_link::OwnedLink<Global>, fictionet_layer_ip::OwnedIp<Global>>;

fn iface(wire: &mut Wire) -> Iface {
    let mut iface = Iface::new(
        host_arenas(),
        ip_arenas(1500, 16),
        None,
        fictionet_layer_link::Sources {
            nd: NdSource::new([1; 32]),
            dad: DadSource::new([2; 32]),
        },
        PortSource::new([3; 32]),
        fictionet_core::Ipv4IdKey::new([4; 32]),
        1500,
        wire,
        Instant::from_millis(0),
    )
    .expect("the MTU fits");
    let own = Cidr::new(Address::V4(HERE), 24).unwrap();
    let mut other = set(Heap::tcp(), Heap::udp()).expect("nothing uses the layers");
    assert!(iface.set_ip_addrs(&[own], &mut other));
    iface
}

fn refused<M: Made>(tcp: Tcp<M>, udp: Udp<M>, why: NewError) {
    assert_eq!(set(tcp, udp).err(), Some(why));
}

/// An active OPEN to port 80 of the peer.
fn connect<M: TcpLayerMemory>(tcp: &mut Tcp<M>) -> TcpName {
    open_active(
        tcp,
        0,
        0,
        (Address::V4(HERE), 5000),
        (Address::V4(PEER), 80),
    )
}

/// Every segment `tcp` sends at `now`.
fn sent<M: TcpLayerMemory>(tcp: &mut Tcp<M>, now: u64) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    while let Some(head) = Layer::prepare(tcp, now) {
        let mut segment = vec![0; head.len];
        Layer::emit(tcp, now, &mut segment);
        out.push(segment);
    }
    out
}

/// `segment` arrives at `to` from `from`.
fn arrive<M: TcpLayerMemory>(
    tcp: &mut Tcp<M>,
    now: u64,
    segment: &[u8],
    from: [u8; 4],
    to: [u8; 4],
) {
    let mut packet = vec![0; 20];
    packet[0] = 0x45;
    packet[12..16].copy_from_slice(&from);
    packet[16..20].copy_from_slice(&to);
    packet.extend_from_slice(segment);
    let endpoints = DatagramEndpoints::V4 {
        source: u32::from_be_bytes(from),
        destination: u32::from_be_bytes(to),
    };
    let d = Datagram {
        endpoints,
        traffic_class: 0,
        delivery: DatagramDelivery::Unicast,
        source_class: endpoints.source_class(false, false),
        packet: &packet[..],
        start: 20,
        end: packet.len() as u32,
        specific: Specific::Destination,
        link: LinkCast::Unicast,
        reply_allowed: true,
        directed_broadcast: false,
        source_directed_broadcast: false,
        from_outside: true,
        source_anycast: false,
    };
    let _ = Takes::arrive(tcp, now, Up::Upward(Upward::Transport { protocol: 6, d }));
}

/// Carries segments between the host at `HERE` and its peer until neither
/// sends.
fn carry<A: TcpLayerMemory, B: TcpLayerMemory>(here: &mut Tcp<A>, peer: &mut Tcp<B>, now: u64) {
    for _ in 0..32 {
        let out = sent(here, now);
        let back = sent(peer, now);
        if out.is_empty() && back.is_empty() {
            return;
        }
        for s in &out {
            arrive(peer, now, s, HERE, PEER);
        }
        for s in &back {
            arrive(here, now, s, PEER, HERE);
        }
    }
    panic!("the wire never went quiet");
}

/// A connection from the host at `HERE` to a peer, both ESTABLISHED.
fn joined<M: Made>() -> (Tcp<M>, TcpName, Tcp<Heap>, TcpName) {
    let mut here = <M as Made>::tcp();
    let mut peer = <Heap as Made>::tcp();
    let theirs = open_passive(&mut peer, 0, 0, 80);
    let ours = connect(&mut here);
    carry(&mut here, &mut peer, 0);
    assert_eq!(state(&here, ours), Some(TcpState::Established));
    (here, ours, peer, theirs)
}

/// A SYN sent and not answered: its retransmission waits on a timer.
fn retransmission<M: Made>() {
    let mut tcp = <M as Made>::tcp();
    connect(&mut tcp);
    assert_eq!(sent(&mut tcp, 0).len(), 1);
    refused(tcp, M::udp(), NewError::TcpInUse);
}

fn time_wait<M: Made>() {
    let (mut here, ours, mut peer, theirs) = joined::<M>();
    Flow::new(&mut here, ours, 0).close();
    carry(&mut here, &mut peer, 0);
    Flow::new(&mut peer, theirs, 0).close();
    carry(&mut here, &mut peer, 0);
    assert_eq!(state(&here, ours), Some(TcpState::TimeWait));
    refused(here, M::udp(), NewError::TcpInUse);
}

/// A segment to a port no one listens on: its reset has not gone.
fn reset_for_a_segment<M: Made>() {
    let mut peer = <Heap as Made>::tcp();
    connect(&mut peer);
    let mut here = <M as Made>::tcp();
    arrive(&mut here, 0, &sent(&mut peer, 0)[0], PEER, HERE);
    refused(here, M::udp(), NewError::TcpInUse);
}

fn reset_of_an_abort<M: Made>() {
    let (mut here, ours, _, _) = joined::<M>();
    Flow::new(&mut here, ours, 0).abort();
    assert_eq!(state(&here, ours), None);
    refused(here, M::udp(), NewError::TcpInUse);
}

/// Octets no one read, of a connection the peer's reset closed.
fn unread<M: Made>() {
    let (mut here, ours, mut peer, theirs) = joined::<M>();
    assert_eq!(Flow::new(&mut peer, theirs, 0).send(b"secret"), Ok(6));
    carry(&mut here, &mut peer, 0);
    Flow::new(&mut peer, theirs, 0).abort();
    carry(&mut here, &mut peer, 0);
    assert_eq!(state(&here, ours), None);
    assert_eq!(here.readable(ours).0, b"secret");
    refused(here, M::udp(), NewError::TcpInUse);
}

/// A connection the peer's reset closed, with nothing to read: a RECEIVE on
/// its row still answers the reset.
fn reset_by_the_peer<M: Made>() {
    let (mut here, ours, mut peer, theirs) = joined::<M>();
    Flow::new(&mut peer, theirs, 0).abort();
    carry(&mut here, &mut peer, 0);
    assert_eq!(state(&here, ours), None);
    assert_eq!(here.readable(ours).0, []);
    refused(here, M::udp(), NewError::TcpInUse);
}

/// Text queued behind a SYN and closed before the SYN went: CLOSED, nothing
/// to send, and a report no one took. The set drops the report, as it does
/// for every connection a set's socket did not open.
fn report_waiting<M: Made>() {
    let mut here = <M as Made>::tcp();
    let ours = connect(&mut here);
    let mut flow = Flow::new(&mut here, ours, 0);
    assert_eq!(flow.send(b"text"), Ok(4));
    flow.close();
    assert_eq!(state(&here, ours), None);
    assert_eq!(sent(&mut here, 0), Vec::<Vec<u8>>::new());
    let mut set = set(here, M::udp()).expect("nothing the layer holds is left");
    let h = set.add_tcp(&TCP).expect("a free row");
    assert_eq!(
        set.tcp_mut().recv_slice(h, &mut [0; 4]),
        Err(RecvError::InvalidState)
    );
    let local = ListenEndpoint {
        address: None,
        port: 81,
    };
    assert_eq!(set.tcp_mut().listen(h, local), Ok(()));
}

/// A listener opened before the set. A set that took it would give its row
/// to the first socket, which could not listen.
fn listening<M: Made>() {
    let mut tcp = <M as Made>::tcp();
    open_passive(&mut tcp, 0, 0, 80);
    match set(tcp, M::udp()) {
        Err(e) => assert_eq!(e, NewError::TcpInUse),
        Ok(mut set) => {
            let h = set.add_tcp(&TCP).expect("a free row");
            let local = ListenEndpoint {
                address: None,
                port: 81,
            };
            assert_eq!(set.tcp_mut().listen(h, local), Ok(()));
            panic!("the set took a listener");
        }
    }
}

fn bound<M: Made>() -> Udp<M> {
    let mut udp = M::udp();
    let request = BindRequest {
        address: None,
        port: 5000,
        remote: None,
    };
    assert!(matches!(udp.bind_at(1, &request), BindOutcome::Bound(_)));
    udp
}

/// Closes the bound port, as the set does for a socket it removes.
fn close<M: Made>(udp: &mut Udp<M>) {
    udp.rows.row_mut(1).expect("the row").close();
}

fn queue<M: Made>(udp: &mut Udp<M>) {
    let answer = udp.call(
        0,
        ToUdp::Send(SendRequest {
            src_port: 5000,
            source: None,
            destination: Address::V4(PEER),
            dst_port: 9,
            data: b"datagram",
            options: &[],
            tos: None,
            ttl: None,
            dont_fragment: false,
            checksum_off: false,
        }),
        &mut [],
    );
    assert!(answer.is_some(), "the send is answered");
}

/// The set refuses `udp`, which holds a datagram. A set that took it would
/// never send the datagram.
fn datagram_refused<M: Made>(udp: Udp<M>) {
    match set(M::tcp(), udp) {
        Err(e) => assert_eq!(e, NewError::UdpInUse),
        Ok(mut set) => {
            let mut wire = Wire::new();
            let mut iface = iface(&mut wire);
            let _ = iface.poll(Instant::from_millis(0), &mut wire, &mut set);
            assert_eq!(wire.sent, 1, "the datagram leaves");
            panic!("the set took a datagram to send");
        }
    }
}

/// A datagram queued before the set, its port open or closed since.
fn datagram_queued<M: Made>() {
    let mut udp = bound::<M>();
    queue(&mut udp);
    datagram_refused(udp);
    let mut udp = bound::<M>();
    queue(&mut udp);
    close(&mut udp);
    datagram_refused(udp);
}

/// A port bound before the set.
fn port_bound<M: Made>() {
    refused(M::tcp(), bound::<M>(), NewError::UdpInUse);
}

/// IP refused a datagram, and no one was told yet.
fn send_refused<M: Made>() {
    let mut udp = bound::<M>();
    queue(&mut udp);
    assert!(Layer::prepare(&mut udp, 0).is_some());
    Layer::unsent(&mut udp, 0, SendRefusal::NoRoute);
    close(&mut udp);
    refused(M::tcp(), udp, NewError::UdpInUse);
}

/// The calls that set a layer up leave it free.
fn set_up<M: Made>() {
    let mut tcp = <M as Made>::tcp();
    tcp.set_cookie_key(CookieKey::new([9; 32]));
    tcp.set_device_mtu(1500);
    let mut udp = M::udp();
    udp.set_sizes(1400, 1400);
    assert!(set(tcp, udp).is_ok());
}

/// Layers used and wholly settled again are taken, and their first
/// connection works from the time they reached.
fn used_and_settled<M: Made>() {
    let (mut here, ours, mut peer, _) = joined::<M>();
    Flow::new(&mut here, ours, 9_000).abort();
    carry(&mut here, &mut peer, 9_000);
    while !matches!(Takes::pull(&mut here, 9_000), Pulled::Nothing) {}
    assert!(here.settle(0));
    let mut udp = bound::<M>();
    close(&mut udp);
    first_connection(set(here, udp).expect("nothing uses the layers"));
}

/// The row of a listener that was aborted is not settled, so TCP still gives
/// it the generation of its OPEN. It holds nothing, so the layer is taken, and
/// the row takes the set's first connection.
fn aborted_listener<M: Made>() {
    let mut here = <M as Made>::tcp();
    let listener = open_passive(&mut here, 0, 0, 80);
    Flow::new(&mut here, listener, 9_000).abort();
    first_connection(set(here, <M as Made>::udp()).expect("nothing uses the layers"));
}

/// The first sockets of a set on layers used until 9 s work.
fn first_connection<M: Made>(mut set: SocketSet<M, M>) {
    let mut wire = Wire::new();
    let mut iface = iface(&mut wire);
    let at = |ms| Instant::from_millis(ms);
    let _ = iface.poll(at(9_000), &mut wire, &mut set);
    assert_eq!(iface.poll_at(at(9_000), &set), None);
    let h = set.add_tcp(&TCP).expect("a free row");
    assert_eq!(
        set.tcp_mut().recv_slice(h, &mut [0; 4]),
        Err(RecvError::InvalidState)
    );
    set.tcp_mut()
        .connect(
            h,
            &mut iface,
            Endpoint {
                address: Address::V4(PEER),
                port: 80,
            },
            ListenEndpoint::default(),
        )
        .expect("the row takes an OPEN");
    let _ = iface.poll(at(9_000), &mut wire, &mut set);
    assert_eq!(wire.sent, 1, "the SYN");
    let again = iface.poll_at(at(9_000), &set).expect("its retransmission");
    assert_eq!(again, at(10_000));
    let _ = iface.poll(again, &mut wire, &mut set);
    assert_eq!(wire.sent, 2, "the SYN again");
    let u = set.add_udp(&UDP).expect("a free row");
    let local = ListenEndpoint {
        address: None,
        port: 5000,
    };
    assert_eq!(iface.bind_udp(&mut set, u, local), Ok(()));
}

#[test]
fn a_connection_waiting_on_a_timer_is_refused() {
    retransmission::<Heap>();
    retransmission::<Fixed>();
}

#[test]
fn a_time_wait_row_is_refused() {
    time_wait::<Heap>();
    time_wait::<Fixed>();
}

#[test]
fn a_reset_owed_for_a_segment_is_refused() {
    reset_for_a_segment::<Heap>();
    reset_for_a_segment::<Fixed>();
}

#[test]
fn the_reset_of_an_abort_is_refused() {
    reset_of_an_abort::<Heap>();
    reset_of_an_abort::<Fixed>();
}

#[test]
fn unread_octets_are_refused() {
    unread::<Heap>();
    unread::<Fixed>();
}

#[test]
fn a_connection_the_peer_reset_is_refused() {
    reset_by_the_peer::<Heap>();
    reset_by_the_peer::<Fixed>();
}

#[test]
fn a_report_not_taken_is_dropped() {
    report_waiting::<Heap>();
    report_waiting::<Fixed>();
}

#[test]
fn a_listener_is_refused() {
    listening::<Heap>();
    listening::<Fixed>();
}

/// Queues that hold no datagram, or not the least one a host must take, are no
/// socket's, whatever the free places have.
fn no_such_queues<M: Made>() {
    let mut set = set(M::tcp(), M::udp()).expect("nothing uses the layers");
    for buffers in [
        UdpBuffers::new().datagrams(0).bytes(0),
        UDP.datagrams(0),
        UDP.bytes(MIN_RECEIVE_BUFFER - 1),
    ] {
        assert_eq!(set.add_udp(&buffers), Err(Full));
    }
    set.add_udp(&UDP).expect("a free row");
}

#[test]
fn queues_of_a_size_no_socket_has_are_refused() {
    no_such_queues::<Heap>();
    no_such_queues::<Fixed>();
}

#[test]
fn a_queued_datagram_is_refused() {
    datagram_queued::<Heap>();
    datagram_queued::<Fixed>();
}

#[test]
fn a_bound_port_is_refused() {
    port_bound::<Heap>();
    port_bound::<Fixed>();
}

#[test]
fn a_refusal_not_reported_is_refused() {
    send_refused::<Heap>();
    send_refused::<Fixed>();
}

#[test]
fn layers_set_up_are_taken() {
    set_up::<Heap>();
    set_up::<Fixed>();
}

/// A refused `listen` or `connect` opened no row: the socket's row is free as
/// soon as the socket is removed, with no poll between.
fn refused_open<M: Made>(open: impl Fn(&mut SocketSet<M, M>, &mut Iface, TcpHandle)) {
    let mut wire = Wire::new();
    let mut iface = iface(&mut wire);
    let mut set = set(<M as Made>::tcp(), <M as Made>::udp()).expect("nothing uses the layers");
    let all = [(); ROWS].map(|()| set.add_tcp(&TCP).expect("a free row"));
    assert_eq!(set.add_tcp(&TCP), Err(Full), "every row is taken");
    for h in all {
        open(&mut set, &mut iface, h);
        assert_eq!(set.remove_tcp(h), Ok(()));
        let again = set.add_tcp(&TCP).expect("the row of the refused socket");
        assert_eq!(set.add_tcp(&TCP), Err(Full), "one row was given back");
        assert_eq!(set.tcp().status(again).map(|s| s.state), Ok(State::Closed));
    }
}

/// The same of an OPEN that TCP itself refuses: another socket has a
/// connection between the same ends.
fn refused_by_tcp<M: Made>() {
    let mut wire = Wire::new();
    let mut iface = iface(&mut wire);
    let mut set = set(<M as Made>::tcp(), <M as Made>::udp()).expect("nothing uses the layers");
    let all = [(); ROWS].map(|()| set.add_tcp(&TCP).expect("a free row"));
    let mut connect = |set: &mut SocketSet<M, M>, h| {
        let remote = Endpoint {
            address: Address::V4(PEER),
            port: 80,
        };
        let local = ListenEndpoint {
            address: Some(Address::V4(HERE)),
            port: 5000,
        };
        set.tcp_mut().connect(h, &mut iface, remote, local)
    };
    assert_eq!(connect(&mut set, all[0]), Ok(()));
    assert_eq!(connect(&mut set, all[1]), Err(ConnectError::InvalidState));
    assert_eq!(set.remove_tcp(all[1]), Ok(()));
    let again = set.add_tcp(&TCP).expect("the row of the refused socket");
    assert_eq!(set.add_tcp(&TCP), Err(Full), "one row was given back");
    assert_eq!(connect(&mut set, again), Err(ConnectError::InvalidState));
}

/// The IPv4 packet with the SYN the peer sends to port 80 of the host at
/// `HERE`.
fn syn() -> Vec<u8> {
    let mut peer = <Heap as Made>::tcp();
    open_active(
        &mut peer,
        0,
        0,
        (Address::V4(PEER), 5000),
        (Address::V4(HERE), 80),
    );
    let segment = sent(&mut peer, 0).remove(0);
    let mut packet = vec![0x45, 0, 0, 0, 0, 1, 0, 0, 64, 6, 0, 0];
    packet.extend_from_slice(&PEER);
    packet.extend_from_slice(&HERE);
    packet[2..4].copy_from_slice(&(20 + segment.len() as u16).to_be_bytes());
    let mut sum = 0;
    for two in packet.chunks(2) {
        sum += u32::from(u16::from_be_bytes([two[0], two[1]]));
    }
    let sum = !((sum & 0xffff) + (sum >> 16)) as u16;
    packet[10..12].copy_from_slice(&sum.to_be_bytes());
    packet.extend_from_slice(&segment);
    packet
}

/// Of two sockets that listen on one port, the one bound to the address a
/// SYN names takes it, whichever listened first.
fn the_bound_listener_takes_the_syn<M: Made>() {
    let every_address = ListenEndpoint {
        address: None,
        port: 80,
    };
    let here = ListenEndpoint {
        address: Some(Address::V4(HERE)),
        port: 80,
    };
    for [first, second] in [[every_address, here], [here, every_address]] {
        let mut wire = Wire::new();
        let mut iface = iface(&mut wire);
        let mut set = set(<M as Made>::tcp(), <M as Made>::udp()).expect("nothing uses the layers");
        let sockets = [first, second].map(|local| {
            let h = set.add_tcp(&TCP).expect("a free row");
            assert_eq!(set.tcp_mut().listen(h, local), Ok(()));
            (h, local)
        });
        wire.bring = Some(syn());
        let _ = iface.poll(Instant::from_millis(1), &mut wire, &mut set);
        assert_eq!(wire.sent, 1, "the SYN is answered");
        for (h, local) in sockets {
            let expected = if local == here {
                State::SynReceived
            } else {
                State::Listen
            };
            assert_eq!(set.tcp().status(h).map(|s| s.state), Ok(expected));
        }
    }
}

#[test]
fn a_listener_bound_to_the_address_takes_the_syn() {
    the_bound_listener_takes_the_syn::<Heap>();
    the_bound_listener_takes_the_syn::<Fixed>();
}

#[test]
fn a_connect_tcp_refuses_leaves_its_row_free() {
    refused_by_tcp::<Heap>();
    refused_by_tcp::<Fixed>();
}

#[test]
fn a_refused_listen_leaves_its_row_free() {
    fn open<M: Made>(set: &mut SocketSet<M, M>, _: &mut Iface, h: TcpHandle) {
        let no_port = ListenEndpoint::default();
        assert_eq!(
            set.tcp_mut().listen(h, no_port),
            Err(ListenError::Unaddressable)
        );
    }
    refused_open::<Heap>(open);
    refused_open::<Fixed>(open);
}

#[test]
fn a_refused_connect_leaves_its_row_free() {
    fn open<M: Made>(set: &mut SocketSet<M, M>, iface: &mut Iface, h: TcpHandle) {
        let no_port = Endpoint {
            address: Address::V4(PEER),
            port: 0,
        };
        assert_eq!(
            set.tcp_mut()
                .connect(h, iface, no_port, ListenEndpoint::default()),
            Err(ConnectError::Unaddressable)
        );
    }
    refused_open::<Heap>(open);
    refused_open::<Fixed>(open);
}

#[test]
fn a_layer_with_an_aborted_listener_is_taken() {
    aborted_listener::<Heap>();
    aborted_listener::<Fixed>();
}

#[test]
fn layers_used_and_settled_are_taken() {
    used_and_settled::<Heap>();
    used_and_settled::<Fixed>();
}
