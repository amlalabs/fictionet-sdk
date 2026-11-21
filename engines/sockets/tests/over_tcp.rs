//! The socket layer over TCP (`fictionet_engine_tcp::host::Tcp`), with
//! nothing between them but items moved across: the layer's TCP commands
//! (`ToTransport::Tcp`) are `Tcp`'s many-streams commands, and `Tcp`'s
//! many-streams events are the layer's `FromTransport::Tcp`. UDP is absent.
//! Two hosts, each a socket layer over a `Tcp`, are joined by moving
//! segments between them: a listener and an active open meet, data goes
//! both ways and is read in place with RECEIVE, STATUS and room to write
//! come up, and both sides close.

use std::boxed::Box;
use std::collections::VecDeque;
use std::rc::Rc;
use std::vec::Vec;

use fictionet_core::byte_stream::octets::Octets;
use fictionet_core::net::Address;
use fictionet_core::pool::{FreeList, Id, Slot};
use fictionet_core::{Down, FromIter, SM, Source, Stream, Time, Up};
use fictionet_engine_sockets::{
    Command, Event, FromTransport, Held, Link, Record, Sockets, ToTransport, streams,
};
use fictionet_engine_tcp::host::{
    Arenas, Bucket, Endpoint, Fact, HostConfig, Incoming, Ip, IpInput, IpOutput, OpenOptions, Row,
    SendParams, Socket, SocketPair, Status, Tcp,
};
use fictionet_engine_tcp::{
    Arrival, CallError, Parts, Payload, Report, SegmentIn, State, TcpConnection, ToIp, ToUser,
};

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

/// IP's view of a host with one address.
struct Net(Address);

impl Ip for Net {
    fn directed_broadcast(&self, _: &Address) -> bool {
        false
    }
    fn is_local(&self, address: &Address) -> bool {
        address.same(&self.0)
    }
    fn source(&self, _: &Address, _: u8) -> Option<Address> {
        Some(self.0)
    }
    fn max_sizes(&self, _: &Address, _: &Address, _: u8) -> (usize, usize) {
        (1480, 1480)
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
    type Ip = Vec<Option<ToIp<Buf>>>;
    type User = Vec<Option<ToUser<Bytes>>>;
    type Deferred = Vec<Option<fictionet_engine_tcp::rules::Raw<Buf>>>;
}

type Conn = TcpConnection<Mem>;

impl fictionet_engine_tcp::host::Memory for Mem {
    type Handle = Id;
    type Rows = FreeList<Row<Conn, Id>, Box<[Slot<Row<Conn, Id>>]>>;
    type Buckets = Box<[Bucket<Id>]>;
    type Spare = Vec<Option<Parts<Self>>>;
}

type TcpHost = Tcp<Net, Mem>;

/// One connection's memory.
fn parts() -> Parts<Mem> {
    Parts {
        packets: Heap,
        held: std::vec![0; 128],
        board: std::vec![0; 129],
        sent: std::vec![fictionet_engine_tcp::send::Sent::EMPTY; 32],
        ip: (0..48).map(|_| None).collect(),
        user: (0..32).map(|_| None).collect(),
        deferred: (0..48).map(|_| None).collect(),
    }
}

type Rec = Record<Endpoint, SocketPair>;
type Hel = Held<Fact, CallError>;
/// The socket layer with TCP's types: what OPEN names, the socket pair,
/// buffers, SEND's octets and parameters, STATUS's answer, TCP's facts and
/// errors. UDP's datagrams and ICMP messages are `()`: UDP is absent.
type Layer = Sockets<
    FreeList<Rec, Box<[Slot<Rec>]>>,
    FreeList<Hel, Box<[Slot<Hel>]>>,
    Box<[Link]>,
    Endpoint,
    SocketPair,
    Bytes,
    Buf,
    (),
    (),
    Status,
    SendParams,
    Fact,
    CallError,
>;
type UserCommand = Command<Endpoint, Bytes, Buf, (), SendParams>;
type UserEvent =
    Event<Endpoint, SocketPair, Bytes, Buf, (), (), Status, SendParams, Fact, CallError>;
type TcpCommand = fictionet_engine_tcp::host::Command<Id, Buf, Bytes>;
type TcpEvent = fictionet_engine_tcp::host::Event<Id, Bytes>;
type FromTcp = FromTransport<SocketPair, Bytes, (), (), Status, Fact, CallError>;

const A: Address = Address::V4(0x0a00_0001);
const B: Address = Address::V4(0x0a00_0002);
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
    tcp: Box<TcpHost>,
    layer: Box<Layer>,
    down: Moving<TcpCommand>,
    up: Moving<Up<FromTcp>>,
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
        };
        let settings = fictionet_engine_tcp::Config::default();
        let rows: Vec<Slot<Row<Conn, Id>>> = (0..RECORDS).map(|_| Slot::empty()).collect();
        let memory = Arenas {
            rows: FreeList::new(rows.into_boxed_slice()),
            buckets: std::vec![Bucket::empty(); 2 * RECORDS].into_boxed_slice(),
            spare: (0..RECORDS).map(|_| Some(parts())).collect(),
        };
        let tcp = Tcp::new(config, Net(address), settings, memory, &mut entropy).expect("a host");
        let records: Vec<Slot<Rec>> = (0..RECORDS).map(|_| Slot::empty()).collect();
        let held: Vec<Slot<Hel>> = (0..RECORDS).map(|_| Slot::empty()).collect();
        let layer = Sockets::new(
            FreeList::new(records.into_boxed_slice()),
            FreeList::new(held.into_boxed_slice()),
            std::vec![Link::EMPTY; 2 * RECORDS].into_boxed_slice(),
        );
        Self {
            tcp: Box::new(tcp),
            layer: Box::new(layer),
            down: Moving(None),
            up: Moving(None),
            told: VecDeque::new(),
        }
    }

    /// The user's call.
    fn call(&mut self, now: u64, command: UserCommand) {
        let mut one = FromIter([Down(command)].into_iter());
        let _ = SM::<Down<UserCommand>>::step(&mut *self.layer, Time(now), &mut one);
        self.settle(now);
    }

    /// Moves items between the layer and `Tcp` until neither has one the
    /// other takes, then collects what the layer told the user.
    fn settle(&mut self, now: u64) {
        loop {
            let mut moved = false;
            if self.down.0.is_none() {
                match Source::<Down<ToTransport<Endpoint, Bytes, Buf, (), SendParams>>>::next(
                    &mut *self.layer,
                ) {
                    Some(Down(ToTransport::Tcp(command))) => self.down.0 = Some(command),
                    Some(Down(ToTransport::Udp(_))) => panic!("UDP is absent"),
                    None => {}
                }
            }
            if self.down.0.is_some() {
                let _ = SM::<TcpCommand>::step(&mut *self.tcp, Time(now), &mut self.down);
                moved |= self.down.0.is_none();
            }
            if self.up.0.is_none() {
                self.up.0 =
                    Source::<TcpEvent>::next(&mut *self.tcp).map(|e| Up(FromTransport::Tcp(e)));
            }
            if self.up.0.is_some() {
                let _ = SM::<Up<FromTcp>>::step(&mut *self.layer, Time(now), &mut self.up);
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

    /// The segments `Tcp` has for IP, as the other host's IP hands them up.
    fn sent(&mut self) -> Vec<IpInput<Buf>> {
        let mut out = Vec::new();
        while let Some(output) = Source::<IpOutput<Buf>>::next(&mut *self.tcp) {
            let IpOutput::Send {
                pair,
                request: ToIp::Segment { segment, .. },
                mptcp,
                ..
            } = output
            else {
                continue;
            };
            out.push(IpInput::Segment(Incoming {
                source: pair.local.address,
                destination: pair.remote.address,
                arrival: SegmentIn {
                    source_port: pair.local.port,
                    destination_port: pair.remote.port,
                    arrival: Arrival {
                        segment,
                        broadcast_destination: false,
                        source_valid: true,
                        more: false,
                        ce: false,
                        return_route: None,
                    },
                    ip_options: Payload::empty(),
                    mptcp,
                },
            }));
        }
        out
    }

    fn deliver(&mut self, now: u64, segments: Vec<IpInput<Buf>>) {
        let mut feed = FromIter(segments.into_iter());
        let _ = SM::<IpInput<Buf>>::step(&mut *self.tcp, Time(now), &mut feed);
        self.settle(now);
    }

    /// What the layer told the user since the last look.
    fn events(&mut self) -> Vec<UserEvent> {
        self.told.drain(..).collect()
    }

    /// The octets ready on `connection`, read in place where TCP holds
    /// them (its slot's `readable`), then taken with RECEIVE.
    fn read(&mut self, now: u64, connection: Id) -> Vec<u8> {
        let slot = self.layer.slot_of(connection).expect("TCP named the slot");
        let (first, second) = self.tcp.readable(&slot);
        let mut text = first.to_vec();
        text.extend_from_slice(second);
        let count = text.len() as u64;
        self.call(
            now,
            Command::Stream {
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
        if to_a.is_empty() && to_b.is_empty() {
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
        address: None,
        port,
        remote,
        options: OpenOptions::kept(),
    }
}

fn send(connection: Id, text: &[u8]) -> UserCommand {
    Command::Stream {
        connection,
        call: streams::Call::Send {
            data: Octets::new(Buf(Rc::from(text))),
            params: SendParams::flags(false, true),
        },
    }
}

fn readable(events: &[UserEvent], connection: Id) -> Option<u64> {
    events.iter().find_map(|e| match e {
        Event::Stream {
            connection: c,
            notice: streams::Notice::Readable { ready },
        } if *c == connection => Some(*ready),
        _ => None,
    })
}

fn reported(events: &[UserEvent], connection: Id, report: Report) -> bool {
    events.iter().any(|e| {
        matches!(e, Event::Stream {
            connection: c,
            notice: streams::Notice::Report(Fact::Report(r)),
        } if *c == connection && *r == report)
    })
}

fn closed(events: &[UserEvent], connection: Id) -> bool {
    events.iter().any(|e| {
        matches!(e, Event::Closed { connection: c, receive, send }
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
    b.call(
        0,
        Command::Bind {
            endpoint: endpoint(80, None),
            backlog: 1,
            receive,
            send: send_buffer,
        },
    );
    let [Event::Bound { binding }] = b.events()[..] else {
        panic!("bound");
    };
    // An active OPEN, named at once by the layer.
    let (receive, send_buffer) = buffers();
    a.call(
        0,
        Command::Open {
            endpoint: endpoint(0, Some(server)),
            receive,
            send: send_buffer,
        },
    );
    let [Event::Opening { connection: mine }] = a.events()[..] else {
        panic!("opening");
    };
    // The handshake: TCP tells each side its connection is open.
    exchange(a, b, 0);
    let Some(pair) = a.events().iter().find_map(|e| match e {
        Event::Opened { connection, peer } if *connection == mine => Some(*peer),
        _ => None,
    }) else {
        panic!("A's connection opened");
    };
    assert_eq!(pair.remote, server);
    let client = pair.local;
    assert!(b.events().iter().any(|e| matches!(e,
        Event::NewConnection { binding: n, peer } if *n == binding && peer.remote == client)));
    b.call(1, Command::Accept { binding });
    let Some(theirs) = b.events().iter().find_map(|e| match e {
        Event::Accepted {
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
    a.call(2, send(mine, b"hello from A"));
    exchange(a, b, 2);
    assert_eq!(readable(&b.events(), theirs), Some(12));
    assert_eq!(b.read(3, theirs), b"hello from A");
    assert!(a.events().iter().any(|e| matches!(e,
        Event::Writable { connection, room } if *connection == mine && *room == 4096)));
    b.call(4, send(theirs, b"and back"));
    exchange(a, b, 4);
    assert_eq!(readable(&a.events(), mine), Some(8));
    assert_eq!(a.read(5, mine), b"and back");
    exchange(a, b, 5);
}

/// STATUS's answer for `connection` on `host`.
fn status(host: &mut Host, now: u64, connection: Id) -> Status {
    host.call(now, Command::Status { connection });
    let Some(info) = host.events().iter().find_map(|e| match e {
        Event::Status {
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
    let close = |connection| Command::Stream {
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
