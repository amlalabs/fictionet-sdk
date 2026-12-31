//! End-to-end HTTP/1.1 over `SocketStream` over two `Net`s connected
//! by an in-memory Ethernet pipe.
//!
//! `crates/engines/http1` runs unchanged directly against `SocketStream`, which drives
//! a TCP stream of a `Net` through the view returned by `Net::tcp_mut`.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use super::allocator::{FullNet, build_full};
use fictionet_codec::parse::Span;
use fictionet_core::{Address, Cidr};
use fictionet_core::{Time, byte_stream::octets::Octets};
use fictionet_engine_http1::{
    Command, Config as HttpConfig, Event, Head, Http1, NoClock, RequestContext, ResponseContext,
};
use fictionet_interface_byte_stream::socket::{MakeBuffer, SocketStream, TcpSocketFacade};
use fictionet_interface_byte_stream::{Event as ByteEvent, Segment};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::error::{ListenError, RecvError};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp::{State, TcpBuffers, TcpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, TcpStream};

use fictionet_proto_http1::{
    http1 as proto,
    http1::{BodyKind, Field, Limits, Version},
};

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

struct Pipe {
    rx: Shared,
    tx: Shared,
    sent: Rc<RefCell<usize>>,
    frame: Vec<u8>,
}

impl Pipe {
    fn pair(a_to_b: Shared, b_to_a: Shared, sent: Rc<RefCell<usize>>) -> (Self, Self) {
        let client_dev = Pipe {
            frame: Vec::new(),
            rx: b_to_a.clone(),
            tx: a_to_b.clone(),
            sent: sent.clone(),
        };
        let server_dev = Pipe {
            frame: Vec::new(),
            rx: a_to_b,
            tx: b_to_a,
            sent,
        };
        (client_dev, server_dev)
    }
}

impl Device for Pipe {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.frame = self.rx.borrow_mut().pop_front()?;
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        let packet = core::mem::take(&mut self.frame);
        *self.sent.borrow_mut() += 1;
        assert!(*self.sent.borrow() < 200_000, "runaway sending");
        self.tx.borrow_mut().push_back(packet);
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ethernet,
            max_transmission_unit: 1514,
            ..DeviceCapabilities::default()
        }
    }
}

fn make_net(device: &mut Pipe, last: u8, connections: usize) -> FullNet {
    let hardware = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last]));
    let mut net = build_full(
        Net::builder(hardware, super::secrets_of(u64::from(last), last)).tcp_capacity(connections),
        device,
    );
    net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, last]), 24).unwrap()])
        .unwrap();
    net
}

struct NetPair {
    client: FullNet,
    server: FullNet,
    client_dev: Pipe,
    server_dev: Pipe,
    now_ms: i64,
    /// The buffers of its connections.
    tcp: TcpBuffers,
}

impl NetPair {
    /// Two ends whose TCP connections have `buffer`-octet buffers.
    fn new(buffer: usize) -> Self {
        let a_to_b = Rc::new(RefCell::new(VecDeque::new()));
        let b_to_a = Rc::new(RefCell::new(VecDeque::new()));
        let sent = Rc::new(RefCell::new(0));
        let (mut client_dev, mut server_dev) = Pipe::pair(a_to_b, b_to_a, sent);
        let client = make_net(&mut client_dev, 1, 2);
        let server = make_net(&mut server_dev, 2, 1);
        Self {
            client,
            server,
            client_dev,
            server_dev,
            now_ms: 0,
            tcp: super::memory::tcp_of(buffer),
        }
    }

    // The two devices in each copy share their own pair of frame queues.
    fn fork(&self) -> Self {
        let a_to_b = Rc::new(self.client_dev.tx.as_ref().clone());
        let b_to_a = Rc::new(self.server_dev.tx.as_ref().clone());
        let sent = Rc::new(self.client_dev.sent.as_ref().clone());
        let (client_dev, server_dev) = Pipe::pair(a_to_b, b_to_a, sent);
        Self {
            client: self.client.clone(),
            server: self.server.clone(),
            client_dev,
            server_dev,
            now_ms: self.now_ms,
            tcp: self.tcp,
        }
    }

    fn poll_network(&mut self) {
        self.now_ms += 1;
        let t = Instant::from_millis(self.now_ms);
        self.client.poll(t, &mut self.client_dev);
        self.server.poll(t, &mut self.server_dev);
    }

    fn time(&self) -> Time {
        Time(self.now_ms as u64)
    }
}

#[derive(Clone)]
struct Buf(Rc<[u8]>);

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

struct BufAlloc;

impl MakeBuffer<Buf> for BufAlloc {
    fn alloc(&mut self, len: usize) -> Option<Buf> {
        Some(Buf(Rc::from(vec![0u8; len])))
    }
}

#[derive(Clone)]
struct Parts {
    octets: Vec<u8>,
    fields: Vec<Field>,
}

impl Parts {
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
struct Knowledge;

impl proto::Knowledge for Knowledge {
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

type Engine = Http1<Buf, Parts, 1024, 270, 4, 12, 6, Knowledge, NoClock>;
type Cmd = Command<Buf, Parts>;
const STREAM_N: usize = 16;
type Stream = SocketStream<Buf, STREAM_N>;

const SEGMENT: usize = 1460;

fn http_config(segment: usize) -> HttpConfig {
    HttpConfig {
        decoder: proto::Config {
            limits: Limits {
                max_target: 256,
                max_header: 512,
                max_method: 16,
                max_trailer: 256,
                max_field_line: 256,
                max_status_line: 282,
            },
            max_content: 1 << 20,
        },
        idle_timeout: None,
        continue_wait: 1000,
        peer_known_11: true,
        user_octets: 16_384,
        transport_octets: 16_384,
        piece: segment.min(1024),
        stream_segment: segment,
        stream_backing: 4096,
        failed_pipeline: false,
    }
}

#[derive(Clone, Debug, Default)]
struct Seen {
    requests: Vec<(Vec<u8>, Vec<u8>)>,
    statuses: Vec<u16>,
    bodies: Vec<Vec<u8>>,
    current_body: Vec<u8>,
    ends: usize,
    closed: bool,
}

struct Endpoint {
    engine: Engine,
    stream: Stream,
    pending: VecDeque<Cmd>,
    seen: Seen,
}

impl Endpoint {
    fn new(now: Time, server: bool, segment: usize) -> Self {
        Self {
            engine: Engine::new(now, http_config(segment), server, Knowledge, NoClock)
                .expect("valid http1 config"),
            stream: Stream::builder(Segment {
                bytes: segment,
                backing_bytes: 4096,
            })
            .queue_bytes(segment * 8)
            .build()
            .expect("valid stream config"),
            pending: VecDeque::new(),
            seen: Seen::default(),
        }
    }

    fn fork_after_commands(&self) -> Self {
        assert!(self.pending.is_empty());
        Self {
            engine: self.engine.clone(),
            stream: self.stream.clone(),
            pending: VecDeque::new(),
            seen: self.seen.clone(),
        }
    }

    fn pull_app(&mut self) {
        while let Some(event) = self.engine.give_above() {
            match event {
                Event::RequestHead { .. } => {
                    let head = *self.engine.request();
                    let octets = self.engine.octets();
                    self.seen.requests.push((
                        octets[head.method.start..head.method.end].to_vec(),
                        octets[head.target.start..head.target.end].to_vec(),
                    ));
                    self.seen.current_body.clear();
                }
                Event::ResponseHead { status, .. } => {
                    self.seen.statuses.push(status);
                    self.seen.current_body.clear();
                }
                Event::Content { bytes, .. } => {
                    self.seen.current_body.extend_from_slice(bytes.bytes());
                }
                Event::EndMessage { .. } => {
                    self.seen.ends += 1;
                    self.seen
                        .bodies
                        .push(std::mem::take(&mut self.seen.current_body));
                }
                Event::Closed => {
                    self.seen.closed = true;
                }
                _ => {}
            }
        }
    }

    /// The engine's commands for the stream, a batch of at most the
    /// stream's `STREAM_N` while it has room.
    fn down(&mut self) {
        let mut remaining = STREAM_N;
        while remaining > 0 && self.stream.command_room() {
            let Some(command) = self.engine.give_below() else {
                break;
            };
            self.stream.take(command).expect("the stream takes it");
            remaining -= 1;
        }
    }

    fn step(&mut self, sock: &mut impl TcpSocketFacade, now: Time) {
        while self.engine.room_above() {
            let Some(command) = self.pending.pop_front() else {
                break;
            };
            assert!(self.engine.take_above(now, command).is_ok());
        }
        self.engine.step(now);

        self.down();
        let _ = self.stream.drive(sock, &mut BufAlloc);
        while self.engine.room_below() {
            let Some(event) = self.stream.give() else {
                break;
            };
            assert!(self.engine.take_below(now, event).is_ok());
        }
        self.engine.step(now);
        self.pull_app();

        if self.engine.wake().is_some_and(|due| due.0 <= now.0) {
            self.engine.step(now);
            self.pull_app();
        }
        self.down();
        let _ = self.stream.drive(sock, &mut BufAlloc);
    }
}

fn get_request(target: &[u8], close: bool) -> Cmd {
    let mut uri = b"http://example.test".to_vec();
    uri.extend_from_slice(target);
    let fields: Vec<(&[u8], &[u8])> = if close {
        vec![(b"Host", b"example.test"), (b"Connection", b"close")]
    } else {
        vec![(b"Host", b"example.test")]
    };
    let (head, spans) = Parts::new(&[b"GET", target, &uri], &fields);
    Command::Request {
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
        room: Buf(Rc::from(vec![0u8; 1024])),
        kind: BodyKind::None,
        wait: false,
    }
}

fn post_request(target: &[u8], body: &[u8]) -> Vec<Cmd> {
    let mut uri = b"http://example.test".to_vec();
    uri.extend_from_slice(target);
    let len = format!("{}", body.len()).into_bytes();
    let (head, spans) = Parts::new(
        &[b"POST", target, &uri],
        &[(b"Host", b"example.test"), (b"Content-Length", &len)],
    );
    vec![
        Command::Request {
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
            room: Buf(Rc::from(vec![0u8; 1024])),
            kind: BodyKind::Length(body.len() as u64),
            wait: false,
        },
        Command::Content(Octets::new(Buf(Rc::from(body)))),
        Command::Finish,
    ]
}

fn ok_response(body: &[u8], chunk_size: usize, close: bool) -> Vec<Cmd> {
    let len = format!("{}", body.len()).into_bytes();
    let fields: Vec<(&[u8], &[u8])> = if close {
        vec![(b"Content-Length", &len), (b"Connection", b"close")]
    } else {
        vec![(b"Content-Length", &len)]
    };
    let (head, spans) = Parts::new(&[b"OK"], &fields);
    let mut cmds = vec![Command::Response {
        head,
        context: ResponseContext {
            get_length: Some(body.len() as u64),
            upgrade_acceptable: Span { start: 0, end: 0 },
            client_needs_downgrade: false,
        },
        version: Version::HTTP_11,
        status: 200,
        reason: spans[0],
        room: Buf(Rc::from(vec![0u8; 1024])),
        kind: BodyKind::Length(body.len() as u64),
        drain: true,
    }];
    for chunk in body.chunks(chunk_size) {
        cmds.push(Command::Content(Octets::new(Buf(Rc::from(chunk)))));
    }
    cmds.push(Command::Finish);
    cmds
}

/// Opens a connection from the client's port `client_port` to the
/// server's port 80: the client's stream and the server's, both
/// ESTABLISHED. The server's listener takes this one connection only.
fn connect_pair(net: &mut NetPair, client_port: u16) -> (TcpStream, TcpStream) {
    let mut listener = net
        .server
        .listen(80, 1, net.tcp, TcpOptions::new())
        .expect("server listen");
    let client = net
        .client
        .connect(
            (Address::V4([10, 0, 0, 2]), 80),
            client_port,
            net.tcp,
            TcpOptions::new(),
        )
        .expect("client connect");
    let mut server = None;
    for _ in 0..64 {
        net.poll_network();
        if server.is_none() {
            server = net.server.accept(&mut listener).unwrap();
        }
        let c = net.client.tcp(&client).status().unwrap().state;
        let s = server
            .as_ref()
            .map(|s| net.server.tcp(s).status().unwrap().state);
        if c == State::Established && s == Some(State::Established) {
            net.server.close(listener).unwrap();
            return (client, server.expect("server is established"));
        }
    }
    panic!("TCP handshake did not establish");
}

fn drive_both_until(
    net: &mut NetPair,
    client_stream: &TcpStream,
    server_stream: &TcpStream,
    client: &mut Endpoint,
    server: &mut Endpoint,
    mut done: impl FnMut(&Endpoint, &Endpoint) -> bool,
) {
    for _ in 0..500 {
        let now = net.time();
        client.step(&mut net.client.tcp_mut(client_stream), now);
        server.step(&mut net.server.tcp_mut(server_stream), now);
        net.poll_network();
        if done(client, server) {
            return;
        }
    }
    panic!(
        "timed out waiting for HTTP/1 over SocketStream progress (client={:?}, server={:?})",
        client.seen, server.seen
    );
}

#[test]
fn keep_alive_gets_post_connection_close_and_second_connection() {
    let mut net = NetPair::new(8192);
    let (client_handle, server_handle) = connect_pair(&mut net, 40001);

    let mut client = Endpoint::new(net.time(), false, SEGMENT);
    let mut server = Endpoint::new(net.time(), true, SEGMENT);

    // 1. First keep-alive GET.
    client.pending.push_back(get_request(b"/one", false));
    drive_both_until(
        &mut net,
        &client_handle,
        &server_handle,
        &mut client,
        &mut server,
        |_, s| s.seen.ends == 1,
    );
    assert_eq!(
        server.seen.requests,
        vec![(b"GET".to_vec(), b"/one".to_vec())]
    );

    server
        .pending
        .extend(ok_response(b"first response body", 512, false));
    drive_both_until(
        &mut net,
        &client_handle,
        &server_handle,
        &mut client,
        &mut server,
        |c, _| c.seen.ends == 1,
    );
    assert_eq!(client.seen.statuses, vec![200]);
    assert_eq!(client.seen.bodies, vec![b"first response body".to_vec()]);

    // 2. Second keep-alive GET on the same TCP connection.
    client.pending.push_back(get_request(b"/two", false));
    drive_both_until(
        &mut net,
        &client_handle,
        &server_handle,
        &mut client,
        &mut server,
        |_, s| s.seen.ends == 2,
    );
    server
        .pending
        .extend(ok_response(b"second response body", 512, false));
    drive_both_until(
        &mut net,
        &client_handle,
        &server_handle,
        &mut client,
        &mut server,
        |c, _| c.seen.ends == 2,
    );
    assert_eq!(client.seen.statuses, vec![200, 200]);
    assert_eq!(client.seen.bodies[1], b"second response body");

    // 3. POST with body on the same keep-alive connection.
    client
        .pending
        .extend(post_request(b"/submit", b"posted payload"));
    drive_both_until(
        &mut net,
        &client_handle,
        &server_handle,
        &mut client,
        &mut server,
        |_, s| s.seen.ends == 3,
    );
    assert_eq!(
        server.seen.requests[2],
        (b"POST".to_vec(), b"/submit".to_vec())
    );
    assert_eq!(server.seen.bodies[2], b"posted payload");

    server.pending.extend(ok_response(b"accepted", 512, false));
    drive_both_until(
        &mut net,
        &client_handle,
        &server_handle,
        &mut client,
        &mut server,
        |c, _| c.seen.ends == 3,
    );
    assert_eq!(client.seen.bodies[2], b"accepted");

    // 4. Request with Connection: close closes cleanly on both sides.
    client.pending.push_back(get_request(b"/bye", true));
    drive_both_until(
        &mut net,
        &client_handle,
        &server_handle,
        &mut client,
        &mut server,
        |_, s| s.seen.ends == 4,
    );
    server.pending.extend(ok_response(b"goodbye", 512, true));
    drive_both_until(
        &mut net,
        &client_handle,
        &server_handle,
        &mut client,
        &mut server,
        |c, s| {
            c.seen.ends == 4
                && c.seen.closed
                && s.seen.closed
                && c.stream.is_closed()
                && s.stream.is_closed()
        },
    );
    assert_eq!(client.seen.bodies[3], b"goodbye");
    assert!(client.stream.is_closed());
    assert!(server.stream.is_closed());

    // 5. Re-listen server socket and serve a second connection cleanly.
    // Wait for server socket to reach Closed (passive close) or abort TIME_WAIT if active.
    let server_closed = |net: &mut NetPair, s: &TcpStream| {
        net.server.tcp(s).status().unwrap().state == State::Closed
    };
    for _ in 0..32 {
        net.poll_network();
        if server_closed(&mut net, &server_handle) {
            break;
        }
    }
    // The server's only row is free again for the second listener.
    let old = server_handle;
    if net.server.tcp(&old).status().unwrap().state != State::Closed {
        net.server.abort(old).unwrap();
    } else {
        net.server.close(old).unwrap();
    }
    let (client2_handle, server_handle) = connect_pair(&mut net, 40002);

    let mut client2 = Endpoint::new(net.time(), false, SEGMENT);
    let mut server2 = Endpoint::new(net.time(), true, SEGMENT);
    client2.pending.push_back(get_request(b"/again", true));
    drive_both_until(
        &mut net,
        &client2_handle,
        &server_handle,
        &mut client2,
        &mut server2,
        |_, s| s.seen.ends == 1,
    );
    server2
        .pending
        .extend(ok_response(b"second connection works", 512, true));
    drive_both_until(
        &mut net,
        &client2_handle,
        &server_handle,
        &mut client2,
        &mut server2,
        |c, s| {
            c.seen.ends == 1
                && c.seen.closed
                && s.seen.closed
                && c.stream.is_closed()
                && s.stream.is_closed()
        },
    );
    assert_eq!(client2.seen.statuses, vec![200]);
    assert_eq!(
        client2.seen.bodies,
        vec![b"second connection works".to_vec()]
    );
}

#[test]
fn malformed_http1_request_returns_400_and_closes_cleanly() {
    let mut net = NetPair::new(4096);
    let (client_handle, server_handle) = connect_pair(&mut net, 40010);

    let mut server = Endpoint::new(net.time(), true, SEGMENT);

    // HTTP/1.1 request without a required Host header.
    let raw = b"GET / HTTP/1.1\r\n\r\n";
    assert_eq!(net.client.tcp_mut(&client_handle).send(raw), Ok(raw.len()));

    let mut response = Vec::new();
    let mut peer_finished = false;
    let mut client_closed = false;
    for _ in 0..200 {
        let now = net.time();
        server.step(&mut net.server.tcp_mut(&server_handle), now);
        net.poll_network();

        let mut client_sock = net.client.tcp_mut(&client_handle);
        if !peer_finished {
            let mut buf = [0u8; 512];
            match client_sock.recv(&mut buf) {
                Ok(n) if n > 0 => response.extend_from_slice(&buf[..n]),
                Err(RecvError::Finished) => {
                    peer_finished = true;
                }
                _ => {}
            }
        }
        if peer_finished && !client_closed {
            client_sock.shutdown().unwrap();
            client_closed = true;
        }
        if peer_finished && server.seen.closed && server.stream.is_closed() {
            break;
        }
    }

    assert!(
        response.starts_with(b"HTTP/1.1 400"),
        "expected 400 response, got {:?}",
        String::from_utf8_lossy(&response)
    );
    assert!(peer_finished, "server did not close TCP after 400");
    assert!(server.seen.closed);
    assert!(server.stream.is_closed());
}

#[test]
fn byte_stream_abort_survives_immediate_close_and_releases_the_slot() {
    let mut net = NetPair::new(2048);
    let (client, server) = connect_pair(&mut net, 40021);
    assert!(matches!(
        net.server.listen(81, 1, net.tcp, TcpOptions::new()),
        Err(ListenError::Full)
    ));

    let mut transport = Stream::builder(Segment {
        bytes: 1024,
        backing_bytes: 4096,
    })
    .queue_bytes(4096)
    .build()
    .expect("valid stream");
    assert!(
        transport
            .take(fictionet_interface_byte_stream::Command::Abort)
            .is_ok()
    );
    assert!(transport.drive(&mut net.server.tcp_mut(&server), &mut BufAlloc));
    net.server.close(server).unwrap();

    // The listener takes the only server row, before any poll sends the reset.
    let replacement = net
        .server
        .listen(81, 1, net.tcp, TcpOptions::new())
        .expect("the closed row is free");
    net.poll_network(); // The server sends the reset.
    net.poll_network(); // The client reads it.
    assert_eq!(
        net.client.tcp_mut(&client).recv(&mut [0]),
        Err(RecvError::Reset)
    );
    net.server.close(replacement).unwrap();
}

#[test]
fn peer_abort_surfaces_failed_event_through_socket_stream() {
    let mut net = NetPair::new(2048);
    let (client_handle, server_handle) = connect_pair(&mut net, 40020);

    let mut stream: Stream = Stream::builder(Segment {
        bytes: 1024,
        backing_bytes: 4096,
    })
    .queue_bytes(4096)
    .build()
    .expect("valid stream");

    net.client.abort(client_handle).unwrap();

    let mut saw_failed = false;
    for _ in 0..64 {
        net.poll_network();
        let mut sock = net.server.tcp_mut(&server_handle);
        let _ = stream.drive(&mut sock, &mut BufAlloc);
        if matches!(stream.give(), Some(ByteEvent::Failed(_))) {
            saw_failed = true;
            break;
        }
    }
    assert!(saw_failed, "expected Event::Failed after peer RST");
}

#[test]
fn large_body_backpressure_over_small_tcp_buffers_preserves_every_byte() {
    let mut net = NetPair::new(512);
    let (client_handle, server_handle) = connect_pair(&mut net, 40030);

    let mut client = Endpoint::new(net.time(), false, 256);
    let mut server = Endpoint::new(net.time(), true, 256);

    let payload: Vec<u8> = (0..12_288).map(|i| (i % 251) as u8).collect();
    client.pending.push_back(get_request(b"/big", true));
    drive_both_until(
        &mut net,
        &client_handle,
        &server_handle,
        &mut client,
        &mut server,
        |_, s| s.seen.ends == 1,
    );
    server.pending.extend(ok_response(&payload, 256, true));
    drive_both_until(
        &mut net,
        &client_handle,
        &server_handle,
        &mut client,
        &mut server,
        |c, s| {
            c.seen.ends == 1
                && c.seen.closed
                && s.seen.closed
                && c.stream.is_closed()
                && s.stream.is_closed()
        },
    );
    assert_eq!(client.seen.statuses, vec![200]);
    assert_eq!(client.seen.bodies[0].len(), payload.len());
    assert_eq!(client.seen.bodies[0], payload);
}

#[test]
fn both_copies_finish_a_half_sent_reply_and_serve_different_requests() {
    let head = b"HTTP/1.1 200 OK\r\nContent-Length: 1024\r\n\r\n";
    let body: Vec<u8> = (0..1024).map(|i| (i % 251) as u8).collect();
    let half = body.len() / 2;
    let mut net = NetPair::new(head.len() + half);
    let (c, s) = connect_pair(&mut net, 40031);
    let mut client = Endpoint::new(net.time(), false, SEGMENT);
    let mut server = Endpoint::new(net.time(), true, SEGMENT);
    client.pending.push_back(get_request(b"/first", false));
    drive_both_until(&mut net, &c, &s, &mut client, &mut server, |_, server| {
        server.seen.ends == 1
    });

    // TCP has room for the head and half of one write. Advance the
    // network and the client while the server still holds the other half.
    let now = net.time();
    for command in ok_response(&body, body.len(), false) {
        server.pending.push_back(command);
        server.step(&mut net.server.tcp_mut(&s), now);
    }
    let status = net.server.tcp(&s).status().unwrap();
    assert_eq!(status.send_queue, status.send_capacity);
    net.poll_network();
    net.poll_network();
    let now = net.time();
    client.step(&mut net.client.tcp_mut(&c), now);
    assert_eq!(client.seen.current_body, body[..half]);
    assert_eq!(server.stream.charged_send(), body.len());

    let mut other_net = net.fork();
    let mut other_client = client.fork_after_commands();
    let mut other_server = server.fork_after_commands();
    let finish = |net: &mut NetPair, client: &mut Endpoint, server: &mut Endpoint, path: &[u8]| {
        drive_both_until(net, &c, &s, client, server, |client, _| {
            client.seen.ends == 1
        });
        assert_eq!(client.seen.bodies[0], body);
        assert_eq!(server.stream.charged_send(), 0);

        client.pending.push_back(get_request(path, true));
        drive_both_until(net, &c, &s, client, server, |_, server| {
            server.seen.ends == 2
        });
        assert_eq!(server.seen.requests[1].1, path);
        server.pending.extend(ok_response(path, 256, true));
        drive_both_until(net, &c, &s, client, server, |client, server| {
            client.seen.closed && server.seen.closed
        });
        assert_eq!(client.seen.statuses, [200, 200]);
        assert_eq!(client.seen.bodies[1], path);
    };
    finish(&mut net, &mut client, &mut server, b"/one");
    assert_eq!(other_client.seen.current_body, body[..half]);
    assert_eq!(other_server.stream.charged_send(), body.len());
    finish(
        &mut other_net,
        &mut other_client,
        &mut other_server,
        b"/two",
    );
    assert_eq!(client.seen.bodies[1], b"/one");
}
