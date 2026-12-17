//! End-to-end HTTP/1.1 over `SocketStream` over two `net::Interface`s connected
//! by an in-memory Ethernet pipe.
//!
//! `engines/http1` runs unchanged directly against `SocketStream`, which drives
//! a TCP stream of a `Net` through `TcpSocketFacade`, here on the stream's
//! in-place calls: `fill_buf` and `consume` to receive, `reserve` and
//! `commit` to send.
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
use fictionet_interface_byte_stream::socket::{
    MakeBuffer, RecvOutcome, SendOutcome, SocketStream, TcpSocketFacade,
};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp::{State, TcpStatus};
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint};
use fictionet_net::{Error, Net, OwnedNet, TcpStream};

use super::memory::net_tcp_only;
use fictionet_proto_http1::http1 as proto;

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

struct Pipe {
    rx: Shared,
    tx: Shared,
    sent: Rc<RefCell<usize>>,
    frame: Vec<u8>,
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

fn make_net(device: &mut Pipe, last: u8, connections: usize, buffer: usize) -> OwnedNet {
    let hardware = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last]));
    let mut net = Net::builder(super::net_config_of(hardware, u64::from(last), last))
        .limits(net_tcp_only(connections, buffer))
        .build(device, Instant::from_millis(0))
        .unwrap();
    net.iface_mut()
        .update_ip_addrs(|a| {
            a.push(IpCidr::new(IpAddress::v4(10, 0, 0, last), 24).unwrap())
                .unwrap()
        })
        .unwrap();
    net
}

/// A TCP stream of a network, as a byte stream drives it; `None` once it
/// was aborted. The facade's questions take `&self` and a view of the
/// network takes it mutably, so the status is read after every call that
/// can change it: nothing polls while a `Sock` lives.
struct Sock<'s> {
    net: &'s mut OwnedNet,
    stream: &'s mut Option<TcpStream>,
    status: Option<TcpStatus>,
}

impl<'s> Sock<'s> {
    fn of(net: &'s mut OwnedNet, stream: &'s mut Option<TcpStream>) -> Self {
        let mut sock = Self {
            net,
            stream,
            status: None,
        };
        sock.refresh();
        sock
    }

    /// Reads the stream's status again.
    fn refresh(&mut self) {
        self.status = match self.stream {
            Some(s) => self.net.tcp(s).status().ok(),
            None => None,
        };
    }

    fn state(&self) -> State {
        self.status.map_or(State::Closed, |s| s.state)
    }
}

impl TcpSocketFacade for Sock<'_> {
    fn recv_ready(&self) -> usize {
        match self.status {
            Some(s) if s.can_recv => s.recv_queue,
            _ => 0,
        }
    }

    fn recv_data(&mut self, buf: &mut [u8]) -> RecvOutcome {
        let Some(stream) = self.stream.as_ref() else {
            return RecvOutcome::Reset;
        };
        let mut tcp = self.net.tcp_mut(stream);
        let n = match tcp.fill_buf() {
            Ok(run) => {
                let n = run.len().min(buf.len());
                buf[..n].copy_from_slice(&run[..n]);
                n
            }
            Err(Error::WouldBlock) => return RecvOutcome::Empty,
            Err(Error::Finished) => return RecvOutcome::Finished,
            Err(_) => {
                return match self.state() {
                    State::Closed => RecvOutcome::Reset,
                    State::CloseWait | State::Closing | State::LastAck | State::TimeWait => {
                        RecvOutcome::Finished
                    }
                    State::Listen
                    | State::SynSent
                    | State::SynReceived
                    | State::Established
                    | State::FinWait1
                    | State::FinWait2 => RecvOutcome::Empty,
                };
            }
        };
        tcp.consume(n).expect("the run held n octets");
        self.refresh();
        if n == 0 {
            RecvOutcome::Empty
        } else {
            RecvOutcome::Data(n)
        }
    }

    fn send_data(&mut self, data: &[u8]) -> SendOutcome {
        let Some(stream) = self.stream.as_ref() else {
            return SendOutcome::Closed;
        };
        let mut tcp = self.net.tcp_mut(stream);
        let n = match tcp.reserve() {
            Ok(room) => {
                let n = room.len().min(data.len());
                room[..n].copy_from_slice(&data[..n]);
                n
            }
            Err(Error::WouldBlock) => return SendOutcome::Full,
            Err(_) => {
                return match self.state() {
                    State::Listen | State::SynSent | State::SynReceived => SendOutcome::Full,
                    State::Established
                    | State::FinWait1
                    | State::FinWait2
                    | State::CloseWait
                    | State::Closing
                    | State::LastAck
                    | State::TimeWait
                    | State::Closed => SendOutcome::Closed,
                };
            }
        };
        tcp.commit(n).expect("the room held n octets");
        self.refresh();
        if n == 0 {
            SendOutcome::Full
        } else {
            SendOutcome::Sent(n)
        }
    }

    fn close(&mut self) {
        if let Some(s) = self.stream.as_ref() {
            let _ = self.net.tcp_mut(s).shutdown();
        }
        self.refresh();
    }

    fn abort(&mut self) {
        if let Some(s) = self.stream.take() {
            let _ = self.net.abort(s);
        }
        self.refresh();
    }

    fn is_closed(&self) -> bool {
        matches!(self.state(), State::Closed)
    }
}

struct NetPair {
    client: OwnedNet,
    server: OwnedNet,
    client_dev: Pipe,
    server_dev: Pipe,
    now_ms: i64,
}

impl NetPair {
    /// Two ends whose TCP connections have `buffer`-octet buffers.
    fn new(buffer: usize) -> Self {
        let a_to_b = Rc::new(RefCell::new(VecDeque::new()));
        let b_to_a = Rc::new(RefCell::new(VecDeque::new()));
        let sent = Rc::new(RefCell::new(0));
        let mut client_dev = Pipe {
            frame: Vec::new(),
            rx: b_to_a.clone(),
            tx: a_to_b.clone(),
            sent: sent.clone(),
        };
        let mut server_dev = Pipe {
            frame: Vec::new(),
            rx: a_to_b,
            tx: b_to_a,
            sent,
        };
        let client = make_net(&mut client_dev, 1, 2, buffer);
        let server = make_net(&mut server_dev, 2, 1, buffer);
        Self {
            client,
            server,
            client_dev,
            server_dev,
            now_ms: 0,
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

    fn step(&mut self, sock: &mut Sock<'_>, now: Time) {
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

/// Opens a connection from the client's port `client_port` to the
/// server's port 80: the client's stream and the server's, both
/// ESTABLISHED. The server's listener takes this one connection only.
fn connect_pair(net: &mut NetPair, client_port: u16) -> (Option<TcpStream>, Option<TcpStream>) {
    let mut listener = net.server.listen(80).expect("server listen");
    let remote = IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 80);
    let client = net
        .client
        .connect(remote, client_port)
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
            return (Some(client), server);
        }
    }
    panic!("TCP handshake did not establish");
}

fn drive_both_until(
    net: &mut NetPair,
    client_stream: &mut Option<TcpStream>,
    server_stream: &mut Option<TcpStream>,
    client: &mut Endpoint,
    server: &mut Endpoint,
    mut done: impl FnMut(&Endpoint, &Endpoint) -> bool,
) {
    for _ in 0..500 {
        let now = net.time();
        client.step(&mut Sock::of(&mut net.client, client_stream), now);
        server.step(&mut Sock::of(&mut net.server, server_stream), now);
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
    let (mut client_handle, mut server_handle) = connect_pair(&mut net, 40001);

    let mut client = Endpoint::new(false, SEGMENT);
    let mut server = Endpoint::new(true, SEGMENT);

    // 1. First keep-alive GET.
    client.pending.push_back(get_request(b"/one", false));
    drive_both_until(
        &mut net,
        &mut client_handle,
        &mut server_handle,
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
        &mut client_handle,
        &mut server_handle,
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
        &mut client_handle,
        &mut server_handle,
        &mut client,
        &mut server,
        |_, s| s.seen.ends == 2,
    );
    server
        .pending
        .extend(ok_response(b"second response body", 512, false));
    drive_both_until(
        &mut net,
        &mut client_handle,
        &mut server_handle,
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
        &mut client_handle,
        &mut server_handle,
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
        &mut client_handle,
        &mut server_handle,
        &mut client,
        &mut server,
        |c, _| c.seen.ends == 3,
    );
    assert_eq!(client.seen.bodies[2], b"accepted");

    // 4. Request with Connection: close closes cleanly on both sides.
    client.pending.push_back(get_request(b"/bye", true));
    drive_both_until(
        &mut net,
        &mut client_handle,
        &mut server_handle,
        &mut client,
        &mut server,
        |_, s| s.seen.ends == 4,
    );
    server.pending.extend(ok_response(b"goodbye", 512, true));
    drive_both_until(
        &mut net,
        &mut client_handle,
        &mut server_handle,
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
    let server_closed = |net: &mut NetPair, s: &Option<TcpStream>| {
        net.server.tcp(s.as_ref().unwrap()).status().unwrap().state == State::Closed
    };
    for _ in 0..32 {
        net.poll_network();
        if server_closed(&mut net, &server_handle) {
            break;
        }
    }
    // The server's only row is free again for the second listener.
    let old = server_handle.take().unwrap();
    if net.server.tcp(&old).status().unwrap().state != State::Closed {
        net.server.abort(old).unwrap();
    } else {
        net.server.close(old).unwrap();
    }
    let (mut client2_handle, mut server_handle) = connect_pair(&mut net, 40002);

    let mut client2 = Endpoint::new(false, SEGMENT);
    let mut server2 = Endpoint::new(true, SEGMENT);
    client2.pending.push_back(get_request(b"/again", true));
    drive_both_until(
        &mut net,
        &mut client2_handle,
        &mut server_handle,
        &mut client2,
        &mut server2,
        |_, s| s.seen.ends == 1,
    );
    server2
        .pending
        .extend(ok_response(b"second connection works", 512, true));
    drive_both_until(
        &mut net,
        &mut client2_handle,
        &mut server_handle,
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
    let (mut client_handle, mut server_handle) = connect_pair(&mut net, 40010);

    let mut server = Endpoint::new(true, SEGMENT);

    // HTTP/1.1 request without a required Host header.
    let raw = b"GET / HTTP/1.1\r\n\r\n";
    let client_stream = client_handle.take().unwrap();
    assert_eq!(net.client.tcp_mut(&client_stream).send(raw), Ok(raw.len()));

    let mut response = Vec::new();
    let mut peer_finished = false;
    let mut client_closed = false;
    for _ in 0..200 {
        let now = net.time();
        server.step(&mut Sock::of(&mut net.server, &mut server_handle), now);
        net.poll_network();

        let mut client_sock = net.client.tcp_mut(&client_stream);
        if !peer_finished {
            let mut buf = [0u8; 512];
            match client_sock.recv(&mut buf) {
                Ok(n) if n > 0 => response.extend_from_slice(&buf[..n]),
                Err(Error::Finished) => {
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
fn peer_abort_surfaces_failed_event_through_socket_stream() {
    let mut net = NetPair::new(2048);
    let (mut client_handle, mut server_handle) = connect_pair(&mut net, 40020);

    let mut stream: Stream = Stream::new(4096, 1024, 4096).expect("valid stream");

    net.client.abort(client_handle.take().unwrap()).unwrap();

    let mut saw_failed = false;
    for _ in 0..64 {
        net.poll_network();
        let mut sock = Sock::of(&mut net.server, &mut server_handle);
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
    let (mut client_handle, mut server_handle) = connect_pair(&mut net, 40030);

    let mut client = Endpoint::new(false, 256);
    let mut server = Endpoint::new(true, 256);

    let payload: Vec<u8> = (0..12_288).map(|i| (i % 251) as u8).collect();
    client.pending.push_back(get_request(b"/big", true));
    drive_both_until(
        &mut net,
        &mut client_handle,
        &mut server_handle,
        &mut client,
        &mut server,
        |_, s| s.seen.ends == 1,
    );
    server.pending.extend(ok_response(&payload, 256, true));
    drive_both_until(
        &mut net,
        &mut client_handle,
        &mut server_handle,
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
