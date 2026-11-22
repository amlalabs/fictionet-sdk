//! The socket layer over TCP (`fictionet_engine_tcp::host::Tcp`), with
//! nothing between them but items moved across: the layer's commands to TCP
//! are `Tcp`'s many-streams commands, and `Tcp`'s many-streams events are
//! what the layer takes from TCP. UDP is absent.
//! Two hosts, each a socket layer over a `Tcp`, are joined by moving
//! segments between them: a listener and an active open meet, data goes
//! both ways and is read in place with RECEIVE, STATUS and room to write
//! come up, and both sides close.

use std::boxed::Box;
use std::collections::VecDeque;
use std::rc::Rc;
use std::vec::Vec;

use fictionet_core::pool::{FreeList, Id, Slot};
use fictionet_core::{Address, Down, FromIter, SM, Source, Stream, Time, Up};
use fictionet_engine_sockets::{
    Command, Event, HeldOf, Link, Memory as LayerMemory, Opening, RecordOf, Sockets, sockets,
    streams,
};
use fictionet_engine_tcp::host::{Arenas, Bucket, Fact, HostConfig, Row, Tcp};
use fictionet_engine_tcp::{
    CallError, Changes, Endpoint, IpRequest, IpUp, OpenOptions, PROTOCOL, Parts, Report,
    SendParams, Socket, SocketPair, State, Status, TcpConnection, Upward,
};
use fictionet_interface_datagrams as datagrams;

/// Octets TCP and the test share.
#[derive(Clone)]
struct Buf(Rc<[u8]>);

impl AsRef<[u8]> for Buf {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl AsMut<[u8]> for Buf {
    fn as_mut(&mut self) -> &mut [u8] {
        Rc::get_mut(&mut self.0).unwrap_or(&mut [])
    }
}

/// A packet as a test makes it: narrowing copies, which a test may do.
impl fictionet_core::pool::Packet for Buf {
    fn part(self, start: usize, end: usize) -> Option<Self> {
        if (start > end) | (end > self.0.len()) {
            return None;
        }
        Some(Self(Rc::from(&self.0[start..end])))
    }
}

/// The packet pool: fresh octets from the heap.
struct Heap;

impl fictionet_core::pool::Packets for Heap {
    type Packet = Buf;
    fn take(&mut self, len: usize) -> Option<Buf> {
        Some(Buf(Rc::from(std::vec![0u8; len])))
    }
}

/// A connection's receive and send buffers.
type Bytes = Vec<u8>;
/// TCP's memory: vectors and a boxed pool of records.
struct Mem;

impl fictionet_engine_tcp::Memory for Mem {
    type Packet = Buf;
    type Packets = Heap;
    type Buffer = Bytes;
    type Bitmap = Vec<u64>;
    type Sent = Vec<fictionet_engine_tcp::send::Sent>;
}

type Conn = TcpConnection<Mem>;

impl fictionet_engine_tcp::host::Memory for Mem {
    type Handle = Id;
    type Rows = FreeList<Row<Conn, Id>, Box<[Slot<Row<Conn, Id>>]>>;
    type Buckets = Box<[Bucket<Id>]>;
    type Spare = Vec<Option<Parts<Self>>>;
}

type TcpHost = Tcp<Mem>;

/// One connection's memory.
fn parts() -> Parts<Mem> {
    Parts {
        packets: Heap,
        held: std::vec![0; 128],
        board: std::vec![0; 129],
        sent: std::vec![fictionet_engine_tcp::send::Sent::EMPTY; 32],
    }
}

/// The socket layer's memory, on the heap, with TCP's types: what OPEN
/// names, the socket pair, buffers, SEND's octets and parameters, STATUS's
/// answer, TCP's facts and errors. UDP's datagrams and ICMP messages are
/// `()`: UDP is absent.
struct LayerMem;

impl LayerMemory for LayerMem {
    type Endpoint = Endpoint;
    type Peer = SocketPair;
    type Buffer = Bytes;
    type Params = SendParams;
    type Settings = Changes;
    type Info = Status;
    type Report = Fact;
    type Error = CallError;
    type Datagram = ();
    type Message = ();
    type Records = FreeList<RecordOf<Self>, Box<[Slot<RecordOf<Self>>]>>;
    type Held = FreeList<HeldOf<Self>, Box<[Slot<HeldOf<Self>>]>>;
    type Links = Box<[Link]>;
}

type Layer = Sockets<LayerMem>;
type UserCommand = Command<LayerMem>;
type UserOpening = Opening<LayerMem>;
type UserEvent = Event<LayerMem>;
type TcpCommand = fictionet_engine_tcp::host::Command<Mem>;
type TcpOpening = fictionet_engine_tcp::host::Opening<Mem>;
type TcpEvent = fictionet_engine_tcp::host::Event<Mem>;

const A: Address = Address::v4(0x0a00_0001);
const B: Address = Address::v4(0x0a00_0002);
const RECORDS: usize = 8;

/// One item waiting to be moved across, shown in place to the machine it
/// goes to, so one that machine cannot take yet stays here.
struct Moving<T>(Option<T>);

impl<T> Source<T> for Moving<T> {
    fn next(&mut self) -> Option<T> {
        self.0.take()
    }
    fn front(&self) -> Option<&T> {
        self.0.as_ref()
    }
    fn discard(&mut self) {
        self.0 = None;
    }
}

/// A host: a socket layer over a `Tcp`, the items in flight between them,
/// and what the layer told its user.
struct Host {
    address: Address,
    tcp: Box<TcpHost>,
    /// IP's answers to the queries `Tcp` asked, as IP hands them up.
    answers: Vec<Up<IpUp<Mem>>>,
    layer: Box<Layer>,
    down: Moving<Down<TcpCommand>>,
    open: Moving<Down<TcpOpening>>,
    up: Moving<Up<TcpEvent>>,
    told: VecDeque<UserEvent>,
}

impl Host {
    fn new(address: Address, seed: u8) -> Self {
        let mut entropy = Stream::new([seed; 32]);
        let config = HostConfig {
            ephemeral_low: 49152,
            ephemeral_high: 65535,
            reset_closed: true,
            recovery: false,
            ttl: 64,
            readiness: fictionet_engine_tcp::host::Readiness::Told,
        };
        let settings = fictionet_engine_tcp::Config::default();
        let rows: Vec<Slot<Row<Conn, Id>>> = (0..RECORDS).map(|_| Slot::empty()).collect();
        let memory = Arenas {
            rows: FreeList::new(rows.into_boxed_slice()),
            buckets: std::vec![Bucket::empty(); 2 * RECORDS].into_boxed_slice(),
            spare: (0..RECORDS).map(|_| Some(parts())).collect(),
            packets: Heap,
        };
        let tcp = Tcp::new(config, settings, memory, &mut entropy).expect("a host");
        let records: Vec<Slot<RecordOf<LayerMem>>> = (0..RECORDS).map(|_| Slot::empty()).collect();
        let held: Vec<Slot<HeldOf<LayerMem>>> = (0..RECORDS).map(|_| Slot::empty()).collect();
        let layer = Sockets::new(
            FreeList::new(records.into_boxed_slice()),
            FreeList::new(held.into_boxed_slice()),
            std::vec![Link::EMPTY; 2 * RECORDS].into_boxed_slice(),
        );
        Self {
            address,
            tcp: Box::new(tcp),
            answers: Vec::new(),
            layer: Box::new(layer),
            down: Moving(None),
            open: Moving(None),
            up: Moving(None),
            told: VecDeque::new(),
        }
    }

    /// The user's bind, listen or open.
    fn opening(&mut self, now: u64, opening: UserOpening) {
        let mut one = FromIter([Down(opening)].into_iter());
        let _ = SM::<Down<UserOpening>>::step(&mut *self.layer, Time(now), &mut one);
        self.settle(now);
    }

    /// `text` sent on `connection`: written in place in the free room of
    /// its send buffer where TCP holds it, through the layer
    /// (`writable_front_mut`), then given with SEND.
    fn send(&mut self, now: u64, connection: Id, text: &[u8]) {
        let room = self
            .layer
            .writable_front_mut(&mut *self.tcp, connection)
            .expect("a send buffer");
        room[..text.len()].copy_from_slice(text);
        self.call(
            now,
            sockets::Command::Stream {
                connection,
                call: streams::Call::Send {
                    count: text.len() as u64,
                    params: SendParams::flags(false, true),
                },
            },
        );
    }

    /// The user's call, carried out at once (a call on a connection goes
    /// straight to its slot in `Tcp`), then what it leads to moved.
    fn call(&mut self, now: u64, command: UserCommand) {
        assert!(
            self.layer
                .call(&mut *self.tcp, Time(now), command)
                .is_none()
        );
        self.settle(now);
    }

    /// Moves items between the layer and `Tcp` until neither has one the
    /// other takes, then collects what the layer told the user.
    fn settle(&mut self, now: u64) {
        loop {
            let mut moved = false;
            if self.open.0.is_none()
                && let Some(Down(opening)) = Source::<Down<TcpOpening>>::next(&mut *self.layer)
            {
                self.open.0 = Some(Down(opening));
            }
            if self.open.0.is_some() {
                let _ = SM::<Down<TcpOpening>>::step(&mut *self.tcp, Time(now), &mut self.open);
                moved |= self.open.0.is_none();
            }
            if self.down.0.is_none()
                && let Some(Down(command)) = Source::<Down<TcpCommand>>::next(&mut *self.layer)
            {
                self.down.0 = Some(Down(command));
            }
            if self.down.0.is_some() {
                let _ = SM::<Down<TcpCommand>>::step(&mut *self.tcp, Time(now), &mut self.down);
                moved |= self.down.0.is_none();
            }
            if self.up.0.is_none() {
                self.up.0 = Source::<Up<TcpEvent>>::next(&mut *self.tcp);
            }
            if self.up.0.is_some() {
                let _ = SM::<Up<TcpEvent>>::step(&mut *self.layer, Time(now), &mut self.up);
                moved |= self.up.0.is_none();
            }
            while let Some(Up(event)) = Source::<Up<UserEvent>>::next(&mut *self.layer) {
                self.told.push_back(event);
                moved = true;
            }
            if !moved {
                return;
            }
        }
    }

    /// The segments `Tcp` has for IP, as the other host's IP hands them up:
    /// each in an IPv4 packet of its own (RFC 791 3.1), the item IP gives.
    fn sent(&mut self) -> Vec<Up<IpUp<Mem>>> {
        let mut out = Vec::new();
        while let Some(Down(output)) = Source::<Down<IpRequest<Mem>>>::next(&mut *self.tcp) {
            let send = match output {
                datagrams::Request::Send(send) => send,
                datagrams::Request::Query(query) => {
                    self.answer(query);
                    continue;
                }
                _ => continue,
            };
            let segment = send.payload.as_ref();
            let (Address::V4(source), Address::V4(destination)) = (send.source, send.destination)
            else {
                continue;
            };
            let mut packet = std::vec![0u8; 20 + segment.len()];
            packet[0] = 0x45;
            packet[2..4].copy_from_slice(&((20 + segment.len()) as u16).to_be_bytes());
            packet[8] = 64;
            packet[9] = PROTOCOL;
            packet[12..16].copy_from_slice(&source);
            packet[16..20].copy_from_slice(&destination);
            packet[20..].copy_from_slice(segment);
            out.push(Up(datagrams::Up::Upward(Upward::Transport {
                protocol: PROTOCOL,
                d: datagrams::Datagram {
                    packet: Buf(Rc::from(packet)),
                    start: 20,
                    end: (20 + segment.len()) as u32,
                    specific: datagrams::Specific::Destination,
                    link: datagrams::LinkCast::Unicast,
                    reply_allowed: true,
                    directed_broadcast: false,
                    source_directed_broadcast: false,
                    from_outside: true,
                    source_anycast: false,
                },
            })));
        }
        out
    }

    /// IP's answer to `query`, for a host with one address and a path
    /// whose datagrams carry 1500 octets each way.
    fn answer(&mut self, query: datagrams::Query<Address>) {
        let reply = match query {
            datagrams::Query::SrcAddr { .. } => datagrams::Reply::SrcAddr {
                local_address: Some(self.address),
            },
            datagrams::Query::MaxSizes { .. } => datagrams::Reply::MaxSizes {
                receive: 1480,
                send: 1480,
            },
            datagrams::Query::Advise {
                positive,
                local_address,
                remote,
                tos,
            } => datagrams::Reply::Advise {
                positive,
                local_address,
                remote,
                tos,
            },
        };
        self.answers.push(Up(datagrams::Up::Answer {
            protocol: PROTOCOL,
            reply,
        }));
    }

    fn deliver(&mut self, now: u64, segments: Vec<Up<IpUp<Mem>>>) {
        let answers = std::mem::take(&mut self.answers);
        let mut feed = FromIter(answers.into_iter().chain(segments));
        let _ = SM::<Up<IpUp<Mem>>>::step(&mut *self.tcp, Time(now), &mut feed);
        self.settle(now);
    }

    /// What the layer told the user since the last look.
    fn events(&mut self) -> Vec<UserEvent> {
        self.told.drain(..).collect()
    }

    /// The octets ready on `connection`, read in place where TCP holds
    /// them, through the layer (`readable`), then taken with RECEIVE.
    fn read(&mut self, now: u64, connection: Id) -> Vec<u8> {
        let (first, second) = self.layer.readable(&*self.tcp, connection);
        let mut text = first.to_vec();
        text.extend_from_slice(second);
        let count = text.len() as u64;
        self.call(
            now,
            sockets::Command::Stream {
                connection,
                call: streams::Call::Receive { count },
            },
        );
        text
    }
}

/// Moves segments both ways at `now` until neither host sends.
fn exchange(a: &mut Host, b: &mut Host, now: u64) {
    for _ in 0..100 {
        let to_b = a.sent();
        let to_a = b.sent();
        if to_a.is_empty() && to_b.is_empty() && a.answers.is_empty() && b.answers.is_empty() {
            return;
        }
        b.deliver(now, to_b);
        a.deliver(now, to_a);
    }
    panic!("the hosts never settled");
}

fn buffers() -> (Bytes, Bytes) {
    (std::vec![0; 4096], std::vec![0; 4096])
}

const fn endpoint(port: u16, remote: Option<Socket>) -> Endpoint {
    Endpoint {
        remote_broadcast: false,
        local_foreign: false,
        address: None,
        port,
        remote,
        route: None,
        options: OpenOptions::kept(),
    }
}

fn readable(events: &[UserEvent], connection: Id) -> Option<u64> {
    events.iter().find_map(|e| match e {
        sockets::Event::Stream {
            connection: c,
            notice: streams::Notice::Readable { ready },
        } if *c == connection => Some(*ready),
        _ => None,
    })
}

fn reported(events: &[UserEvent], connection: Id, report: Report) -> bool {
    events.iter().any(|e| {
        matches!(e, sockets::Event::Stream {
            connection: c,
            notice: streams::Notice::Report(Fact::Report(r)),
        } if *c == connection && *r == report)
    })
}

fn closed(events: &[UserEvent], connection: Id) -> bool {
    events.iter().any(|e| {
        matches!(e, sockets::Event::Closed { connection: c, receive, send }
            if *c == connection && receive.len() == 4096 && send.len() == 4096)
    })
}

/// B binds port 80 and A opens to it; B accepts. Gives A's connection,
/// B's, and A's socket pair.
fn meet(a: &mut Host, b: &mut Host) -> (Id, Id, SocketPair) {
    let server = Socket {
        address: B,
        port: 80,
    };
    // A passive OPEN with a backlog of one, named by TCP.
    let (receive, send_buffer) = buffers();
    b.opening(
        0,
        sockets::Opening::Bind {
            endpoint: endpoint(80, None),
            backlog: 1,
            receive,
            send: send_buffer,
        },
    );
    let [sockets::Event::Bound { binding }] = b.events()[..] else {
        panic!("bound");
    };
    // An active OPEN, named at once by the layer.
    let (receive, send_buffer) = buffers();
    a.opening(
        0,
        sockets::Opening::Open {
            endpoint: endpoint(0, Some(server)),
            receive,
            send: send_buffer,
        },
    );
    let [sockets::Event::Opening { connection: mine }] = a.events()[..] else {
        panic!("opening");
    };
    // The handshake: TCP tells each side its connection is open.
    exchange(a, b, 0);
    let Some(pair) = a.events().iter().find_map(|e| match e {
        sockets::Event::Opened { connection, peer } if *connection == mine => Some(*peer),
        _ => None,
    }) else {
        panic!("A's connection opened");
    };
    assert_eq!(pair.remote, server);
    let client = pair.local;
    assert!(b.events().iter().any(|e| matches!(e,
        sockets::Event::NewConnection { binding: n, peer } if *n == binding && peer.remote == client)));
    b.call(1, sockets::Command::Accept { binding });
    let Some(theirs) = b.events().iter().find_map(|e| match e {
        sockets::Event::Accepted {
            binding: n,
            connection,
            ..
        } if *n == binding => Some(*connection),
        _ => None,
    }) else {
        panic!("accepted");
    };
    (mine, theirs, pair)
}

/// Data both ways, told as octets ready and read in place, and the
/// writer's room told back as it is acknowledged.
fn talk(a: &mut Host, b: &mut Host, mine: Id, theirs: Id) {
    a.send(2, mine, b"hello from A");
    exchange(a, b, 2);
    assert_eq!(readable(&b.events(), theirs), Some(12));
    assert_eq!(b.read(3, theirs), b"hello from A");
    assert!(a.events().iter().any(|e| matches!(e,
        sockets::Event::Writable { connection, room } if *connection == mine && *room == 4096)));
    b.send(4, theirs, b"and back");
    exchange(a, b, 4);
    assert_eq!(readable(&a.events(), mine), Some(8));
    assert_eq!(a.read(5, mine), b"and back");
    exchange(a, b, 5);
}

/// STATUS's answer for `connection` on `host`.
fn status(host: &mut Host, now: u64, connection: Id) -> Status {
    host.call(now, sockets::Command::Status { connection });
    let Some(info) = host.events().iter().find_map(|e| match e {
        sockets::Event::Status {
            connection: c,
            info,
        } if *c == connection => Some(*info),
        _ => None,
    }) else {
        panic!("a STATUS answer");
    };
    info
}

/// A closes, B hears the FIN and closes too, and both get their buffers
/// back: B at once, A after TIME-WAIT.
fn close(a: &mut Host, b: &mut Host, mine: Id, theirs: Id) {
    let close = |connection| sockets::Command::Stream {
        connection,
        call: streams::Call::Close,
    };
    a.call(7, close(mine));
    exchange(a, b, 7);
    assert!(reported(&b.events(), theirs, Report::ConnectionClosing));
    b.call(8, close(theirs));
    exchange(a, b, 8);
    let ended = b.events();
    assert!(reported(&ended, theirs, Report::ClosedNormally));
    assert!(closed(&ended, theirs));
    assert!(!closed(&a.events(), mine));
    a.deliver(300_000, Vec::new());
    let ended = a.events();
    assert!(reported(&ended, mine, Report::ClosedNormally));
    assert!(closed(&ended, mine));
}

#[test]
fn the_socket_layer_runs_over_tcp() {
    let mut a = Host::new(A, 1);
    let mut b = Host::new(B, 2);
    let (mine, theirs, _) = meet(&mut a, &mut b);
    talk(&mut a, &mut b, mine, theirs);
    let info = status(&mut a, 6, mine);
    assert_eq!(info.state, State::Established);
    assert_eq!((info.ready, info.unacknowledged), (0, 0));
    // RCV.WND: the receive buffer less what RFC 9293 section 3.8.6.2.2
    // keeps closed until it is worth offering again.
    assert!((1..=4096).contains(&info.receive_window));
    assert!(info.send_window > 0);
    assert_eq!(status(&mut b, 6, theirs).state, State::Established);
    close(&mut a, &mut b, mine, theirs);
    assert_eq!(a.tcp.records(), 0);
    assert_eq!(b.tcp.records(), 0);
}
