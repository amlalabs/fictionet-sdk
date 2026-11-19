//! Two HTTP/1.1 hosts, each on a real TCP host, with the tests carrying
//! IP datagrams between the TCP hosts and the TCP hosts' answers and
//! notices up. The tests check what crosses: requests reach the server on
//! their own connection, responses reach the client on theirs, and the
//! host's own answers. Never the octets an encoder happens to choose.

use std::boxed::Box;
use std::collections::VecDeque;
use std::rc::Rc;
use std::vec;
use std::vec::Vec;

use fictionet_codec::parse::Span;
use fictionet_core::byte_stream::service::Failure;
use fictionet_core::endpoints::{Ip, One};
use fictionet_core::{Down, SM, Source, Stream, Time, Up};
use fictionet_engine_http1::{
    BodyKind, Event as HttpEvent, Field, Limits, Octets, RequestContext, ResponseContext, Version,
};
use fictionet_engine_tcp::host::{
    self as tcp, Answer, Incoming, IpInput, IpOutput, Settings, TcpHost, World,
};
use fictionet_engine_tcp::{Arrival, IpOutput as Request, Route};
use fictionet_proto_http1::http1 as proto;

use super::*;

/// Octets the engines and the test share.
#[derive(Clone)]
struct Buf(Rc<[u8]>);

impl Buf {
    fn of(bytes: &[u8]) -> Self {
        Self(Rc::from(bytes))
    }

    fn room(length: usize) -> Self {
        Self(Rc::from(vec![0u8; length]))
    }
}

impl AsRef<[u8]> for Buf {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl AsMut<[u8]> for Buf {
    fn as_mut(&mut self) -> &mut [u8] {
        match Rc::get_mut(&mut self.0) {
            Some(bytes) => bytes,
            None => &mut [],
        }
    }
}

#[derive(Clone)]
struct Heap;

impl World<Buf> for Heap {
    fn buffer(&mut self, len: usize) -> Buf {
        Buf::room(len)
    }
    fn option_octets(&self, _: &Option<Route>) -> u32 {
        0
    }
}

/// IP as the TCP host sees it: one address.
struct Net(Address);

impl Ip for Net {
    fn directed_broadcast(&self, _: &Address) -> bool {
        false
    }
    fn is_local(&self, address: &Address) -> bool {
        self.0.same(address)
    }
    fn source(&self, remote: &Address, _: u8) -> Option<Address> {
        if remote.is_v4() == self.0.is_v4() {
            Some(self.0)
        } else {
            None
        }
    }
    fn max_sizes(&self, _: &Address, _: &Address, _: u8) -> (usize, usize) {
        (1480, 1480)
    }
}

/// The parts of a head an application sends.
struct Parts {
    octets: Vec<u8>,
    fields: Vec<Field>,
}

impl Parts {
    /// `words` first, each with its span, then the field lines.
    fn new(words: &[&[u8]], fields: &[(&[u8], &[u8])]) -> (Self, Vec<Span>) {
        let mut octets = Vec::new();
        let mut spans = Vec::new();
        for word in words {
            let start = octets.len();
            octets.extend_from_slice(word);
            spans.push(Span {
                start,
                end: octets.len(),
            });
        }
        let mut lines = Vec::new();
        for (name, value) in fields {
            let start = octets.len();
            octets.extend_from_slice(name);
            let middle = octets.len();
            octets.extend_from_slice(value);
            lines.push(Field {
                name: Span { start, end: middle },
                value: Span {
                    start: middle,
                    end: octets.len(),
                },
            });
        }
        (
            Self {
                octets,
                fields: lines,
            },
            spans,
        )
    }
}

impl Head for Parts {
    fn octets(&self) -> &[u8] {
        &self.octets
    }
    fn fields(&self) -> usize {
        self.fields.len()
    }
    fn field(&self, index: usize) -> Option<Field> {
        self.fields.get(index).copied()
    }
}

#[derive(Clone)]
struct AppKnowledge;

impl Knowledge for AppKnowledge {
    fn list_based(&self, _: &[u8]) -> bool {
        false
    }
    fn connection_specific(&self, _: &[u8]) -> bool {
        false
    }
    fn end_to_end(&self, _: &[u8]) -> bool {
        false
    }
    fn trailer_allowed(&self, _: &[u8]) -> bool {
        false
    }
    fn sensitive_field(&self, _: &[u8], _: &[u8]) -> bool {
        false
    }
    fn other_default_port(&self, _: &[u8]) -> Option<&[u8]> {
        None
    }
    fn layer_below(&self, _: &[u8], _: &[u8]) -> bool {
        false
    }
    fn prefers(&self, _: &[u8], _: &[u8]) -> bool {
        false
    }
    fn honors_request(&self, _: &[u8]) -> bool {
        false
    }
}

/// An origin with no UTC clock.
#[derive(Clone)]
struct NoDate;

impl Clock for NoDate {
    fn date(&self, _: Time) -> Option<[u8; 29]> {
        None
    }
}

const HEAD: usize = 1024;
const LINES: usize = 180;
const PENDING: usize = 4;
const USER: usize = 12;
const WIRE: usize = 6;

type Tcp = TcpHost<Net, Buf, 4, 8, Heap, 16, 8, 32, 129, 8192, 128, 48, 32, 48>;
type Host<const ROWS: usize> =
    Http1Host<Buf, Parts, ROWS, HEAD, LINES, PENDING, USER, WIRE, AppKnowledge, NoDate>;
type Cmd = Command<Buf, Parts>;

const CLIENT: Address = Address::V4(0x0a00_0001);
const SERVER: Address = Address::V4(0x0a00_0002);
const PORT: u16 = 80;

fn connection_config(segment: usize) -> http1::Config {
    http1::Config {
        decoder: proto::Config {
            limits: Limits {
                max_target: 256,
                max_header: 512,
                max_method: 16,
                max_trailer: 256,
                max_field_line: 256,
            },
            max_content: 1 << 20,
        },
        idle_timeout: None,
        continue_wait: 1000,
        peer_known_11: true,
        user_octets: 4096,
        transport_octets: 4096,
        piece: 1024,
        stream_segment: segment,
        stream_backing: 1 << 16,
        failed_pipeline: false,
    }
}

fn tcp_host(address: Address, seed: u8) -> Box<Tcp> {
    let mut entropy = Stream::new([seed; 32]);
    let config = tcp::Config {
        ephemeral_low: 49152,
        ephemeral_high: 65535,
        reset_closed: true,
        recovery: false,
        ttl: 64,
    };
    let settings = Settings {
        config: fictionet_engine_tcp::Config {
            send_capacity: 8192,
            receive_capacity: 8192,
            ..fictionet_engine_tcp::Config::default()
        },
        world: Heap,
    };
    Box::new(Tcp::new(config, Net(address), settings, &mut entropy).expect("valid TCP settings"))
}

fn http_host<const ROWS: usize>(listen: bool, segment: usize) -> Box<Host<ROWS>> {
    let config = Config {
        connection: connection_config(segment),
        listen: if listen {
            Some(Listen {
                address: None,
                port: PORT,
                backlog: 8,
            })
        } else {
            None
        },
    };
    Box::new(Host::<ROWS>::new(config, AppKnowledge, NoDate).expect("valid HTTP settings"))
}

/// Runs `test` on a thread with room for the hosts' tables.
fn big(test: fn()) {
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(test)
        .expect("thread")
        .join()
        .expect("test passed");
}

struct Feed<T>(VecDeque<T>);

impl<T> Source<T> for Feed<T> {
    fn next(&mut self) -> Option<T> {
        self.0.pop_front()
    }
}

/// What the TCP host gave up, wrapped as the HTTP host pulls it.
struct Ups<'a>(&'a mut VecDeque<HostUp<Buf>>);

impl Source<Up<HostUp<Buf>>> for Ups<'_> {
    fn next(&mut self) -> Option<Up<HostUp<Buf>>> {
        self.0.pop_front().map(Up)
    }
}

struct Downs<'a>(&'a mut VecDeque<Cmd>);

impl Source<Down<Cmd>> for Downs<'_> {
    fn next(&mut self) -> Option<Down<Cmd>> {
        self.0.pop_front().map(Down)
    }
}

/// What an application saw.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Got {
    Listening(bool),
    Connected(Option<SocketPair>),
    Accepted(SocketPair),
    Request {
        on: SocketPair,
        method: Vec<u8>,
        target: Vec<u8>,
    },
    Response {
        on: SocketPair,
        status: u16,
    },
    Content {
        on: SocketPair,
        bytes: Vec<u8>,
    },
    End(SocketPair),
    Closed(SocketPair),
    Recovery(SocketPair),
    Http(SocketPair),
    Stream(SocketPair),
    Unknown(SocketPair),
    NotHandedOver(SocketPair),
}

/// One end: an HTTP host on a TCP host, and its application.
struct Side<const ROWS: usize> {
    tcp: Box<Tcp>,
    http: Box<Host<ROWS>>,
    /// What the TCP host gave up and the HTTP host has not pulled.
    up: VecDeque<HostUp<Buf>>,
    /// A command pulled from the HTTP host that the TCP host has not taken.
    call: Option<tcp::Command<Buf>>,
    /// The pairs the TCP host has used.
    pairs: Vec<SocketPair>,
    /// The application's commands not yet taken.
    commands: VecDeque<Cmd>,
    got: Vec<Got>,
    /// A server answers each complete request with its target as content.
    serves: bool,
    /// The targets of the requests each connection has received.
    targets: Vec<(SocketPair, Vec<u8>)>,
}

impl<const ROWS: usize> Side<ROWS> {
    fn new(address: Address, seed: u8, serves: bool, segment: usize) -> Self {
        Self {
            tcp: tcp_host(address, seed),
            http: http_host::<ROWS>(serves, segment),
            up: VecDeque::new(),
            call: None,
            pairs: Vec::new(),
            commands: VecDeque::new(),
            got: Vec::new(),
            serves,
            targets: Vec::new(),
        }
    }

    fn know(&mut self, pair: SocketPair) {
        if !self.pairs.iter().any(|p| p.same(&pair)) {
            self.pairs.push(pair);
        }
    }

    /// One round; what goes to the other side's IP, and whether anything
    /// moved.
    fn round(&mut self, now: Time, arriving: Vec<IpInput<Buf>>) -> (Vec<IpInput<Buf>>, bool) {
        let mut moved = !arriving.is_empty();
        let _ = SM::<IpInput<Buf>>::step(&mut *self.tcp, now, &mut Feed(arriving.into()));
        // A step with no input does something only once the host's wake
        // has come.
        let wake = Wake::wake(&*self.http);
        let idle =
            SM::<Up<HostUp<Buf>>>::step(&mut *self.http, now, &mut Ups(&mut VecDeque::new()));
        if idle == Some(now) {
            assert!(
                wake.is_some_and(|at| at <= now),
                "a step worked before its wake"
            );
            moved = true;
        }
        let before = self.commands.len();
        let stepped = SM::<Down<Cmd>>::step(&mut *self.http, now, &mut Downs(&mut self.commands));
        moved |= (self.commands.len() != before) | (stepped == Some(now));
        let before = self.up.len();
        let stepped = SM::<Up<HostUp<Buf>>>::step(&mut *self.http, now, &mut Ups(&mut self.up));
        moved |= (self.up.len() != before) | (stepped == Some(now));
        self.commands_down(now, &mut moved);
        let out = self.sent(&mut moved);
        self.notices(&mut moved);
        self.application(&mut moved);
        (out, moved)
    }

    /// The HTTP host's commands into the TCP host, each answered.
    fn commands_down(&mut self, now: Time, moved: &mut bool) {
        loop {
            if self.call.is_none() {
                self.call = match Source::<Down<tcp::Command<Buf>>>::next(&mut *self.http) {
                    Some(Down(command)) => Some(command),
                    None => None,
                };
            }
            let Some(command) = self.call.take() else {
                break;
            };
            let mut one = One(Some(command));
            let _ = SM::<tcp::Command<Buf>>::step(&mut *self.tcp, now, &mut one);
            let taken = one.0.is_none();
            self.call = one.0;
            while let Some(answer) = Source::<Answer>::next(&mut *self.tcp) {
                if let Answer::Connected(Ok(pair)) = answer {
                    self.know(pair);
                }
                self.up.push_back(HostUp::Answer(answer));
                *moved = true;
            }
            if !taken {
                break;
            }
            *moved = true;
        }
    }

    /// What the TCP host gives IP, as the other side's IP gives it up.
    fn sent(&mut self, moved: &mut bool) -> Vec<IpInput<Buf>> {
        let mut out = Vec::new();
        while let Some(output) = Source::<IpOutput<Buf>>::next(&mut *self.tcp) {
            *moved = true;
            if let IpOutput::Send {
                pair,
                request: Request::Send(sent),
                ..
            } = output
            {
                self.know(pair);
                out.push(IpInput::Segment(Incoming {
                    source: pair.local.address,
                    destination: pair.remote.address,
                    source_port: pair.local.port,
                    destination_port: pair.remote.port,
                    arrival: Arrival {
                        segment: sent.segment,
                        broadcast_destination: false,
                        source_valid: true,
                        more: false,
                        ce: false,
                        return_route: None,
                    },
                }));
            }
        }
        out
    }

    /// Every connection's notices, with its pair.
    fn notices(&mut self, moved: &mut bool) {
        let mut at = 0;
        while at < self.pairs.len() {
            let pair = self.pairs[at];
            while let Some(notice) = self.tcp.read(&pair) {
                self.up.push_back(HostUp::Notice { pair, notice });
                *moved = true;
            }
            at += 1;
        }
    }

    /// The application reads every event; a server answers each complete
    /// request.
    fn application(&mut self, moved: &mut bool) {
        while let Some(Up(event)) = Source::<Up<Event<Buf>>>::next(&mut *self.http) {
            *moved = true;
            let got = self.see(event);
            if let Got::End(on) = &got {
                if self.serves {
                    self.answer(*on);
                }
            }
            if let Got::Content { on, bytes } = &got {
                if let Some(Got::Content {
                    on: last,
                    bytes: joined,
                }) = self.got.last_mut()
                {
                    if last.same(on) {
                        joined.extend_from_slice(bytes);
                        continue;
                    }
                }
            }
            self.got.push(got);
        }
    }

    fn see(&mut self, event: Event<Buf>) -> Got {
        match event {
            Event::Listening(result) => Got::Listening(result.is_ok()),
            Event::Connected { result, .. } => Got::Connected(result.ok()),
            Event::Accepted(pair) => Got::Accepted(pair),
            Event::Http { connection, event } => self.see_http(connection, event),
            Event::Stream { connection, .. } => Got::Stream(connection),
            Event::Unknown(pair) => Got::Unknown(pair),
            Event::NotHandedOver(pair) => Got::NotHandedOver(pair),
        }
    }

    fn see_http(&mut self, on: SocketPair, event: HttpEvent<Buf>) -> Got {
        match event {
            HttpEvent::RequestHead { .. } => {
                let engine = self.http.connection(&on).expect("the connection's engine");
                let head = *engine.request();
                let octets = engine.octets();
                let method = octets[head.method.start..head.method.end].to_vec();
                let target = octets[head.target.start..head.target.end].to_vec();
                self.targets.push((on, target.clone()));
                Got::Request { on, method, target }
            }
            HttpEvent::ResponseHead { status, .. } => Got::Response { on, status },
            HttpEvent::Content { bytes, .. } => Got::Content {
                on,
                bytes: bytes.bytes().to_vec(),
            },
            HttpEvent::EndMessage { .. } => Got::End(on),
            HttpEvent::Closed => Got::Closed(on),
            HttpEvent::Recovery { .. } => Got::Recovery(on),
            _ => Got::Http(on),
        }
    }

    /// A 200 whose content is the target of the oldest unanswered request
    /// on `on`.
    fn answer(&mut self, on: SocketPair) {
        let Some(at) = self.targets.iter().position(|(pair, _)| pair.same(&on)) else {
            return;
        };
        let (_, body) = self.targets.remove(at);
        let length = std::format!("{}", body.len()).into_bytes();
        let (head, spans) = Parts::new(&[b"OK"], &[(b"Content-Length", &length)]);
        self.commands.push_back(Command::Http {
            connection: on,
            command: http1::Command::Response {
                head,
                context: ResponseContext {
                    get_length: Some(body.len() as u64),
                    upgrade_acceptable: Span { start: 0, end: 0 },
                    client_needs_downgrade: false,
                },
                version: Version::HTTP_11,
                status: 200,
                reason: spans[0],
                room: Buf::room(1024),
                kind: BodyKind::Length(body.len() as u64),
                drain: true,
            },
        });
        let mut start = 0;
        while start < body.len() {
            let end = (start + 1024).min(body.len());
            self.commands.push_back(Command::Http {
                connection: on,
                command: http1::Command::Content(Octets::new(Buf::of(&body[start..end]))),
            });
            start = end;
        }
    }
}

/// A GET for `target` on `on`, with no content.
fn get(on: SocketPair, target: &[u8]) -> Cmd {
    request(on, target, &[(b"Host", b"server")])
}

/// A GET for `target` on `on` with these fields, with no content.
fn request(on: SocketPair, target: &[u8], fields: &[(&[u8], &[u8])]) -> Cmd {
    let uri = [b"http://server".as_slice(), target].concat();
    let (head, spans) = Parts::new(&[b"GET", target, &uri], fields);
    Command::Http {
        connection: on,
        command: http1::Command::Request {
            head,
            context: RequestContext {
                target_uri: spans[2],
                to_proxy: false,
                server_wide: false,
                server_rejected_higher_version: false,
            },
            method: spans[0],
            target: spans[1],
            version: Version::HTTP_11,
            room: Buf::room(1024),
            kind: BodyKind::None,
            wait: false,
        },
    }
}

/// A client and a server.
struct World2<const C: usize, const S: usize> {
    client: Side<C>,
    server: Side<S>,
    now: u64,
    to_client: Vec<IpInput<Buf>>,
    to_server: Vec<IpInput<Buf>>,
}

impl<const C: usize, const S: usize> World2<C, S> {
    fn new(segment: usize) -> Self {
        Self {
            client: Side::new(CLIENT, 1, false, segment),
            server: Side::new(SERVER, 2, true, segment),
            now: 0,
            to_client: Vec::new(),
            to_server: Vec::new(),
        }
    }

    /// Rounds until nothing moves, one millisecond each.
    fn settle(&mut self) {
        let mut quiet = 0;
        let mut rounds = 0;
        while quiet < 3 {
            rounds += 1;
            assert!(rounds < 10_000, "the hosts never settle");
            let now = Time(self.now);
            let (to_server, a) = self.client.round(now, core::mem::take(&mut self.to_client));
            self.to_server.extend(to_server);
            let (to_client, b) = self.server.round(now, core::mem::take(&mut self.to_server));
            self.to_client.extend(to_client);
            quiet = if a | b { 0 } else { quiet + 1 };
            self.now += 1;
        }
    }

    /// Opens a connection from the client; its pair.
    fn connect(&mut self) -> SocketPair {
        let before = self.client.got.len();
        self.client.commands.push_back(Command::Connect(Socket {
            address: SERVER,
            port: PORT,
        }));
        self.settle();
        self.client.got[before..]
            .iter()
            .find_map(|got| match got {
                Got::Connected(pair) => Some(pair.expect("connected")),
                _ => None,
            })
            .expect("the connect is answered")
    }
}

/// The pair as the other end names it.
const fn mirror(p: &SocketPair) -> SocketPair {
    SocketPair {
        local: p.remote,
        remote: p.local,
    }
}

fn content(got: &[Got], on: &SocketPair) -> Vec<u8> {
    let mut all = Vec::new();
    for g in got {
        if let Got::Content { on: at, bytes } = g {
            if at.same(on) {
                all.extend_from_slice(bytes);
            }
        }
    }
    all
}

#[test]
fn a_request_and_its_response_cross_tcp() {
    big(|| {
        let mut world = World2::<4, 4>::new(4096);
        world.settle();
        assert_eq!(world.server.got, vec![Got::Listening(true)]);
        let pair = world.connect();
        world.client.commands.push_back(get(pair, b"/index"));
        world.settle();
        let there = mirror(&pair);
        assert!(world.server.got.contains(&Got::Accepted(there)));
        assert!(world.server.got.contains(&Got::Request {
            on: there,
            method: b"GET".to_vec(),
            target: b"/index".to_vec(),
        }));
        assert!(world.client.got.contains(&Got::Response {
            on: pair,
            status: 200
        }));
        assert_eq!(content(&world.client.got, &pair), b"/index");
        assert!(world.client.got.contains(&Got::End(pair)));
    });
}

#[test]
fn each_connection_carries_its_own_exchange() {
    big(|| {
        let mut world = World2::<4, 4>::new(4096);
        world.settle();
        let pairs = [world.connect(), world.connect(), world.connect()];
        assert!(!pairs[0].same(&pairs[1]) & !pairs[1].same(&pairs[2]));
        let targets: [&[u8]; 3] = [b"/a", b"/bb", b"/ccc"];
        for (pair, target) in pairs.iter().zip(targets) {
            world.client.commands.push_back(get(*pair, target));
        }
        world.settle();
        for (pair, target) in pairs.iter().zip(targets) {
            assert_eq!(content(&world.client.got, pair), target);
            assert!(world.server.got.contains(&Got::Request {
                on: mirror(pair),
                method: b"GET".to_vec(),
                target: target.to_vec(),
            }));
        }
        assert_eq!(world.server.http.connections(), 3);
    });
}

#[test]
fn pipelined_requests_on_one_connection_are_answered_in_order() {
    big(|| {
        let mut world = World2::<4, 4>::new(4096);
        world.settle();
        let pair = world.connect();
        world.client.commands.push_back(get(pair, b"/first"));
        world.client.commands.push_back(get(pair, b"/second"));
        world.settle();
        assert_eq!(content(&world.client.got, &pair), b"/first/second");
        let ends = world
            .client
            .got
            .iter()
            .filter(|g| **g == Got::End(pair))
            .count();
        assert_eq!(ends, 2);
    });
}

#[test]
fn a_delivery_longer_than_a_segment_reaches_the_row_in_parts() {
    big(|| {
        // Every row takes at most 16 octets at a time; TCP delivers more.
        let mut world = World2::<4, 4>::new(32);
        world.settle();
        let pair = world.connect();
        let target: Vec<u8> = core::iter::once(b'/')
            .chain((0u8..200).map(|i| b'a' + i % 26))
            .collect();
        world.client.commands.push_back(get(pair, &target));
        world.settle();
        std::eprintln!(
            "server {:?}\nclient {:?}\nstate {:?}",
            world.server.got,
            world.client.got,
            (
                world.client.commands.len(),
                world.client.http.held.is_some(),
                world.server.http.parked.is_some(),
                world
                    .server
                    .http
                    .connection(&mirror(&pair))
                    .map(|e| (e.live(), e.overrun())),
                world
                    .client
                    .http
                    .connection(&pair)
                    .map(|e| (e.live(), e.overrun()))
            )
        );
        assert_eq!(content(&world.client.got, &pair), target);
        assert!(!world.client.http.connection(&pair).expect("open").overrun());
    });
}

#[test]
fn commands_on_unknown_or_http_connections_are_told() {
    big(|| {
        let mut world = World2::<4, 4>::new(4096);
        world.settle();
        let nowhere = SocketPair {
            local: Socket {
                address: CLIENT,
                port: 1234,
            },
            remote: Socket {
                address: SERVER,
                port: PORT,
            },
        };
        world.client.commands.push_back(get(nowhere, b"/"));
        world.settle();
        assert!(world.client.got.contains(&Got::Unknown(nowhere)));
        let pair = world.connect();
        world.client.commands.push_back(Command::Stream {
            connection: pair,
            command: StreamCommand::Abort,
        });
        world.settle();
        assert!(world.client.got.contains(&Got::NotHandedOver(pair)));
    });
}

#[test]
fn a_connection_with_no_free_row_is_aborted() {
    big(|| {
        // The server has one row.
        let mut world = World2::<4, 1>::new(4096);
        world.settle();
        let first = world.connect();
        let second = world.connect();
        world.client.commands.push_back(get(first, b"/one"));
        world.settle();
        assert_eq!(content(&world.client.got, &first), b"/one");
        assert_eq!(world.server.http.drops(DropReason::NoRow), 1);
        assert_eq!(world.server.http.connections(), 1);
        // The aborted connection's reset ends the client's row.
        assert!(world.client.got.contains(&Got::Closed(second)));
        assert!(world.client.http.connection(&second).is_none());
    });
}

#[test]
fn a_closed_connection_leaves_both_hosts() {
    big(|| {
        let mut world = World2::<4, 4>::new(4096);
        world.settle();
        let pair = world.connect();
        // RFC 9112 9.6: the server closes after the response to a request
        // with the "close" option.
        world.client.commands.push_back(request(
            pair,
            b"/bye",
            &[(b"Host", b"server"), (b"Connection", b"close")],
        ));
        world.settle();
        assert_eq!(content(&world.client.got, &pair), b"/bye");
        assert!(world.client.got.contains(&Got::Closed(pair)));
        assert!(world.server.got.contains(&Got::Closed(mirror(&pair))));
        assert_eq!(world.client.http.connections(), 0);
        assert_eq!(world.server.http.connections(), 0);
    });
}

#[test]
fn notices_are_the_byte_stream_events_they_mean() {
    assert!(matches!(
        event_of::<Buf>(Notice::EndOfStream, 0),
        Some(StreamEvent::Ended(ReceiveEnd::Normal))
    ));
    assert!(matches!(
        event_of::<Buf>(Notice::Closed, 0),
        Some(StreamEvent::Closed)
    ));
    assert!(matches!(
        event_of::<Buf>(Notice::Reset, failure_code(TcpError::Timeout)),
        Some(StreamEvent::Failed(Failure { code })) if code == failure_code(TcpError::Timeout)
    ));
    // An error notice refuses one call; the stream goes on.
    assert!(event_of::<Buf>(Notice::Error(TcpError::Closing), 0).is_none());
    assert!(event_of::<Buf>(Notice::Established, 0).is_none());
    assert!(event_of::<Buf>(Notice::Ok, 0).is_none());
    let data = event_of(Notice::Data(Octets::new(Buf::of(b"abc"))), 0);
    assert!(matches!(data, Some(StreamEvent::Data { span }) if span.bytes() == b"abc"));
    assert!(matches!(
        call_of::<Buf>(StreamCommand::FinishWrite),
        Call::Close
    ));
    assert!(matches!(call_of::<Buf>(StreamCommand::Close), Call::Close));
    assert!(matches!(call_of::<Buf>(StreamCommand::Abort), Call::Abort));
    let write = call_of(StreamCommand::Write {
        span: Octets::new(Buf::of(b"xyz")),
    });
    assert!(matches!(write, Call::Write { data, urgent: false } if data.bytes() == b"xyz"));
}

#[test]
fn a_host_with_no_rows_or_a_connection_that_does_not_fit_is_refused() {
    let config = Config {
        connection: connection_config(4096),
        listen: None,
    };
    assert!(Host::<0>::new(config, AppKnowledge, NoDate).is_none());
    let mut bad = config;
    bad.connection.piece = 0;
    assert!(Host::<2>::new(bad, AppKnowledge, NoDate).is_none());
}
