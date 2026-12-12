//! End-to-end HTTP/1.1 over `SocketStream` over two `net::Interface`s connected
//! by an in-memory Ethernet pipe.
//!
//! `engines/http1` runs unchanged directly against `SocketStream`, which drives
//! `net::socket::tcp::Member` through `TcpSocketFacade`.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_codec::parse::Span;
use fictionet_core::Time;
use fictionet_engine_http1::{
    BodyKind, Command, Config as HttpConfig, Event, Field, Head, Http1, Limits, NoClock, Octets,
    RequestContext, ResponseContext, Version,
};
use fictionet_interface_byte_stream::Event as ByteEvent;
use fictionet_net::iface::{Interface, SocketHandle, SocketSet};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::byte_stream::{MakeBuffer, SocketStream};
use fictionet_net::socket::tcp;
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr};
use fictionet_proto_http1::http1 as proto;

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

struct Pipe {
    rx: Shared,
    tx: Shared,
    sent: Rc<RefCell<usize>>,
}

struct Rx(Vec<u8>);
struct Tx(Shared, Rc<RefCell<usize>>);

impl RxToken for Rx {
    fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
        f(&self.0)
    }
}

impl TxToken for Tx {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
        let mut packet = vec![0; len];
        let r = f(&mut packet);
        *self.1.borrow_mut() += 1;
        assert!(*self.1.borrow() < 200_000, "runaway sending");
        self.0.borrow_mut().push_back(packet);
        r
    }
}

impl Device for Pipe {
    type RxToken<'a> = Rx;
    type TxToken<'a> = Tx;

    fn receive(&mut self, _: Instant) -> Option<(Rx, Tx)> {
        let p = self.rx.borrow_mut().pop_front()?;
        Some((Rx(p), Tx(self.tx.clone(), self.sent.clone())))
    }

    fn transmit(&mut self, _: Instant) -> Option<Tx> {
        Some(Tx(self.tx.clone(), self.sent.clone()))
    }

    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = Medium::Ethernet;
        caps.max_transmission_unit = 1514;
        caps
    }
}

fn make_iface(device: &mut Pipe, last: u8) -> Interface {
    let hardware = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last]));
    let mut iface = Interface::new(
        super::config_of(hardware, u64::from(last)),
        device,
        Instant::from_millis(0),
    );
    iface.update_ip_addrs(|a| {
        a.push(IpCidr::new(IpAddress::v4(10, 0, 0, last), 24))
            .unwrap()
    });
    iface
}

struct NetPair<'a> {
    client_iface: Interface,
    server_iface: Interface,
    client_dev: Pipe,
    server_dev: Pipe,
    client_sockets: SocketSet<'a>,
    server_sockets: SocketSet<'a>,
    now_ms: i64,
}

impl<'a> NetPair<'a> {
    fn new() -> Self {
        let a_to_b = Rc::new(RefCell::new(VecDeque::new()));
        let b_to_a = Rc::new(RefCell::new(VecDeque::new()));
        let sent = Rc::new(RefCell::new(0));
        let mut client_dev = Pipe {
            rx: b_to_a.clone(),
            tx: a_to_b.clone(),
            sent: sent.clone(),
        };
        let mut server_dev = Pipe {
            rx: a_to_b,
            tx: b_to_a,
            sent,
        };
        let client_iface = make_iface(&mut client_dev, 1);
        let server_iface = make_iface(&mut server_dev, 2);
        Self {
            client_iface,
            server_iface,
            client_dev,
            server_dev,
            client_sockets: SocketSet::new(Vec::new()),
            server_sockets: SocketSet::new(Vec::new()),
            now_ms: 0,
        }
    }

    fn poll_network(&mut self) {
        self.now_ms += 1;
        let t = Instant::from_millis(self.now_ms);
        self.client_iface
            .poll(t, &mut self.client_dev, &mut self.client_sockets);
        self.server_iface
            .poll(t, &mut self.server_dev, &mut self.server_sockets);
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

#[derive(Debug, Default)]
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
    fn new(server: bool, segment: usize) -> Self {
        Self {
            engine: Engine::new(http_config(segment), server, Knowledge, NoClock)
                .expect("valid http1 config"),
            stream: Stream::new(segment * 8, segment, 4096).expect("valid stream config"),
            pending: VecDeque::new(),
            seen: Seen::default(),
        }
    }

    fn pull_app(&mut self) {
        while let Some(event) = self.engine.event() {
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
            let Some(command) = self.engine.stream_command() else {
                break;
            };
            self.stream.command(command);
            remaining -= 1;
        }
    }

    fn step(&mut self, sock: &mut tcp::Member<'_>, now: Time) {
        while self.engine.room_above() {
            let Some(command) = self.pending.pop_front() else {
                break;
            };
            self.engine.take_command(now, command);
        }
        self.engine.step(now);

        self.down();
        let _ = self.stream.drive(sock, &mut BufAlloc);
        while self.engine.room_below() {
            let Some(event) = self.stream.give() else {
                break;
            };
            self.engine.take_event(now, event);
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

fn connect_pair(
    net: &mut NetPair<'_>,
    client_handle: SocketHandle,
    server_handle: SocketHandle,
    client_port: u16,
) {
    net.server_sockets
        .get_mut::<tcp::Socket<'_>>(server_handle)
        .listen(80)
        .expect("server listen");
    {
        let cx = net.client_iface.context();
        net.client_sockets
            .get_mut::<tcp::Socket<'_>>(client_handle)
            .connect(cx, (IpAddress::v4(10, 0, 0, 2), 80), client_port)
            .expect("client connect");
    }
    for _ in 0..64 {
        net.poll_network();
        let c = net
            .client_sockets
            .get::<tcp::Socket<'_>>(client_handle)
            .state();
        let s = net
            .server_sockets
            .get::<tcp::Socket<'_>>(server_handle)
            .state();
        if c == tcp::State::Established && s == tcp::State::Established {
            return;
        }
    }
    panic!("TCP handshake did not establish");
}

fn drive_both_until(
    net: &mut NetPair<'_>,
    client_handle: SocketHandle,
    server_handle: SocketHandle,
    client: &mut Endpoint,
    server: &mut Endpoint,
    mut done: impl FnMut(&Endpoint, &Endpoint) -> bool,
) {
    for _ in 0..500 {
        let now = net.time();
        client.step(
            net.client_sockets.get_mut::<tcp::Socket<'_>>(client_handle),
            now,
        );
        server.step(
            net.server_sockets.get_mut::<tcp::Socket<'_>>(server_handle),
            now,
        );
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
    let mut net = NetPair::new();
    let client_handle = net.client_sockets.add(tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 8192]),
        tcp::SocketBuffer::new(vec![0; 8192]),
    ));
    let server_handle = net.server_sockets.add(tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 8192]),
        tcp::SocketBuffer::new(vec![0; 8192]),
    ));

    connect_pair(&mut net, client_handle, server_handle, 40001);

    let mut client = Endpoint::new(false, SEGMENT);
    let mut server = Endpoint::new(true, SEGMENT);

    // 1. First keep-alive GET.
    client.pending.push_back(get_request(b"/one", false));
    drive_both_until(
        &mut net,
        client_handle,
        server_handle,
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
        client_handle,
        server_handle,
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
        client_handle,
        server_handle,
        &mut client,
        &mut server,
        |_, s| s.seen.ends == 2,
    );
    server
        .pending
        .extend(ok_response(b"second response body", 512, false));
    drive_both_until(
        &mut net,
        client_handle,
        server_handle,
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
        client_handle,
        server_handle,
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
        client_handle,
        server_handle,
        &mut client,
        &mut server,
        |c, _| c.seen.ends == 3,
    );
    assert_eq!(client.seen.bodies[2], b"accepted");

    // 4. Request with Connection: close closes cleanly on both sides.
    client.pending.push_back(get_request(b"/bye", true));
    drive_both_until(
        &mut net,
        client_handle,
        server_handle,
        &mut client,
        &mut server,
        |_, s| s.seen.ends == 4,
    );
    server.pending.extend(ok_response(b"goodbye", 512, true));
    drive_both_until(
        &mut net,
        client_handle,
        server_handle,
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
    let client2_handle = net.client_sockets.add(tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 8192]),
        tcp::SocketBuffer::new(vec![0; 8192]),
    ));
    // Wait for server socket to reach Closed (passive close) or abort TIME_WAIT if active.
    for _ in 0..32 {
        net.poll_network();
        if net
            .server_sockets
            .get::<tcp::Socket<'_>>(server_handle)
            .state()
            == tcp::State::Closed
        {
            break;
        }
    }
    if net
        .server_sockets
        .get::<tcp::Socket<'_>>(server_handle)
        .state()
        != tcp::State::Closed
    {
        net.server_sockets
            .get_mut::<tcp::Socket<'_>>(server_handle)
            .abort();
    }
    connect_pair(&mut net, client2_handle, server_handle, 40002);

    let mut client2 = Endpoint::new(false, SEGMENT);
    let mut server2 = Endpoint::new(true, SEGMENT);
    client2.pending.push_back(get_request(b"/again", true));
    drive_both_until(
        &mut net,
        client2_handle,
        server_handle,
        &mut client2,
        &mut server2,
        |_, s| s.seen.ends == 1,
    );
    server2
        .pending
        .extend(ok_response(b"second connection works", 512, true));
    drive_both_until(
        &mut net,
        client2_handle,
        server_handle,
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
    let mut net = NetPair::new();
    let client_handle = net.client_sockets.add(tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 4096]),
        tcp::SocketBuffer::new(vec![0; 4096]),
    ));
    let server_handle = net.server_sockets.add(tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 4096]),
        tcp::SocketBuffer::new(vec![0; 4096]),
    ));

    connect_pair(&mut net, client_handle, server_handle, 40010);

    let mut server = Endpoint::new(true, SEGMENT);

    // HTTP/1.1 request without a required Host header.
    let raw = b"GET / HTTP/1.1\r\n\r\n";
    assert_eq!(
        net.client_sockets
            .get_mut::<tcp::Socket<'_>>(client_handle)
            .send_slice(raw),
        Ok(raw.len())
    );

    let mut response = Vec::new();
    let mut peer_finished = false;
    let mut client_closed = false;
    for _ in 0..200 {
        let now = net.time();
        server.step(
            net.server_sockets.get_mut::<tcp::Socket<'_>>(server_handle),
            now,
        );
        net.poll_network();

        let client_sock = net.client_sockets.get_mut::<tcp::Socket<'_>>(client_handle);
        if !peer_finished {
            let mut buf = [0u8; 512];
            match client_sock.recv_slice(&mut buf) {
                Ok(n) if n > 0 => response.extend_from_slice(&buf[..n]),
                Err(tcp::RecvError::Finished) => {
                    peer_finished = true;
                }
                _ => {}
            }
        }
        if peer_finished && !client_closed {
            client_sock.close();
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
fn peer_abort_surfaces_failed_event_through_socket_stream() {
    let mut net = NetPair::new();
    let client_handle = net.client_sockets.add(tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 2048]),
        tcp::SocketBuffer::new(vec![0; 2048]),
    ));
    let server_handle = net.server_sockets.add(tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 2048]),
        tcp::SocketBuffer::new(vec![0; 2048]),
    ));

    connect_pair(&mut net, client_handle, server_handle, 40020);

    let mut stream: Stream = Stream::new(4096, 1024, 4096).expect("valid stream");

    net.client_sockets
        .get_mut::<tcp::Socket<'_>>(client_handle)
        .abort();

    let mut saw_failed = false;
    for _ in 0..64 {
        net.poll_network();
        let sock = net.server_sockets.get_mut::<tcp::Socket<'_>>(server_handle);
        let _ = stream.drive(sock, &mut BufAlloc);
        if matches!(stream.give(), Some(ByteEvent::Failed(_))) {
            saw_failed = true;
            break;
        }
    }
    assert!(saw_failed, "expected Event::Failed after peer RST");
}

#[test]
fn large_body_backpressure_over_small_tcp_buffers_preserves_every_byte() {
    let mut net = NetPair::new();
    let client_handle = net.client_sockets.add(tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 512]),
        tcp::SocketBuffer::new(vec![0; 512]),
    ));
    let server_handle = net.server_sockets.add(tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 512]),
        tcp::SocketBuffer::new(vec![0; 512]),
    ));

    connect_pair(&mut net, client_handle, server_handle, 40030);

    let mut client = Endpoint::new(false, 256);
    let mut server = Endpoint::new(true, 256);

    let payload: Vec<u8> = (0..12_288).map(|i| (i % 251) as u8).collect();
    client.pending.push_back(get_request(b"/big", true));
    drive_both_until(
        &mut net,
        client_handle,
        server_handle,
        &mut client,
        &mut server,
        |_, s| s.seen.ends == 1,
    );
    server.pending.extend(ok_response(&payload, 256, true));
    drive_both_until(
        &mut net,
        client_handle,
        server_handle,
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
