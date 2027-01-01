//! Independent TCP peer for admission, cancellation and termination.
use fictionet_core::{Address, Cidr, Time};
use fictionet_net::{
    Net, OwnedNet, Secrets, TcpStream,
    address::HardwareAddress,
    error::RecvError,
    phy::{Loopback, Medium},
    socket::{
        LocalPort,
        tcp::{TcpBuffers, TcpOptions},
    },
    time::Instant,
};
use fictionet_web::{Bytes, Field, Limits, Reply, Request, Server, Shared, Site, Turn, Visit};
use std::num::NonZeroUsize;

const IP: Address = Address::V4([10, 0, 0, 1]);
const GET: &[u8] = b"GET /hello HTTP/1.1\r\nHost: local.test\r\n\r\n";
const PART: &[u8] = b"POST /save HTTP/1.1\r\nHost: local.test\r\nContent-Length: 80\r\n\r\nstart";

#[derive(Default)]
struct Store {
    paused: bool,
    overcount: bool,
    log: Vec<(String, usize, Vec<Field>)>,
}

impl Site for Store {
    type Body = Bytes;
    type Upload = usize;
    fn begin(&self, r: Request<'_>) -> Result<usize, Reply<Bytes>> {
        assert_eq!(r.origin.host, "local.test");
        assert_eq!(r.one("x-hop"), Ok(None));
        if r.path_and_query == "/deny" {
            return Err(Reply::empty(401));
        }
        Ok(0)
    }
    fn receive(&self, n: &mut usize, data: &[u8]) -> Result<usize, Reply<Bytes>> {
        assert_ne!(data, b"denied", "content delivered after head rejection");
        if data.starts_with(b"!") {
            return Err(Reply::empty(413));
        }
        if self.overcount {
            return Ok(data.len() + 1);
        }
        if self.paused {
            return Ok(0);
        }
        *n += data.len();
        Ok(data.len())
    }
    fn finish(&mut self, r: Request<'_>, n: usize, t: &[Field], _: Visit<'_>) -> Reply<Bytes> {
        self.log.push((r.path_and_query.into(), n, t.to_vec()));
        if r.path_and_query == "/go" {
            return Reply {
                status: 303,
                fields: vec![(
                    "Location".into(),
                    format!("/{}", "x".repeat(3000)).into_bytes(),
                )],
                body: Bytes::new(Shared::default()),
            };
        }
        Reply {
            status: 200,
            fields: vec![],
            body: Bytes::new(Shared::from(b"saved".to_vec())),
        }
    }
}

struct Test {
    net: OwnedNet,
    device: Loopback,
    server: Server<Store>,
    site: Store,
    peer: TcpStream,
    us: i64,
}
fn open(net: &mut OwnedNet) -> TcpStream {
    net.connect(
        (IP, 80),
        LocalPort::Any,
        TcpBuffers::new(),
        TcpOptions::new(),
    )
    .unwrap()
}
impl Test {
    fn new() -> Self {
        let mut device = Loopback::new(Medium::Ip);
        let secrets = Secrets {
            tcp_sequence_numbers: [1; 32],
            tcp_ports: [2; 32],
            udp_ports: [3; 32],
            ipv4_identifications: [4; 32],
            neighbor_times: [5; 32],
            duplicate_address_nonces: [6; 32],
        };
        let mut net = Net::builder(HardwareAddress::Ip, secrets)
            .build(&mut device, Instant::ZERO)
            .unwrap();
        net.set_ip_addrs(&[Cidr::new(IP, 24).unwrap()]).unwrap();
        let listener = net
            .listen(80, 1, TcpBuffers::new(), TcpOptions::new())
            .unwrap();
        let server = Server::http1(
            listener,
            Limits {
                connections: NonZeroUsize::MIN,
                ..Limits::default()
            },
        );
        let peer = open(&mut net);
        let mut t = Self {
            net,
            device,
            server,
            site: Store::default(),
            peer,
            us: 7_000_000,
        };
        t.move_data();
        assert_eq!(t.server.connections(), 1);
        t
    }
    fn move_data(&mut self) {
        for _ in 0..32 {
            self.net
                .poll(Instant::from_micros(self.us), &mut self.device);
            let step = self
                .server
                .drive(
                    Time(self.us as u64),
                    &mut self.net,
                    &self.site,
                    NonZeroUsize::new(8).unwrap(),
                )
                .unwrap();
            if let Turn::Request(call) = step {
                call.answer(
                    &mut self.site,
                    Visit {
                        user: None,
                        random: [1; 32],
                        unix_seconds: 0,
                    },
                );
            }
        }
    }
    fn send(&mut self, wire: &[u8]) {
        assert_eq!(self.net.tcp_mut(&self.peer).send(wire), Ok(wire.len()));
        self.move_data();
    }
    fn read(&mut self) -> Vec<u8> {
        let mut bytes = Vec::new();
        for _ in 0..16 {
            let mut input = [0; 1024];
            match self.net.tcp_mut(&self.peer).recv(&mut input) {
                Ok(n) => bytes.extend_from_slice(&input[..n]),
                Err(RecvError::Finished) => break,
                Err(RecvError::WouldBlock) => {}
                Err(e) => panic!("{e:?}"),
            }
            self.us += 50_000;
            self.move_data();
        }
        bytes
    }
}

#[test]
fn malformed_request_does_not_reach_the_site() {
    let mut test = Test::new();
    test.send(b"GET / HTTP/1.1\r\nHost: local.test\r\nHost: other.test\r\n\r\n");
    let response = test.read();
    assert!(response.starts_with(b"HTTP/1.1 400 "), "{response:?}");
    assert_eq!(test.site.log.len(), 0);
}

#[test]
fn reset_and_incomplete_upload_do_not_commit() {
    for paused in [true, false] {
        let mut test = Test::new();
        test.site.paused = paused;
        test.send(PART);
        test.net.abort(test.peer.clone()).unwrap();
        test.move_data();
        assert_eq!(test.server.connections(), 0);
        assert_eq!(test.site.log.len(), 0);
    }
}

#[test]
fn chunked_with_a_trailer_then_the_next_request() {
    let mut test = Test::new();
    let request=b"POST http://local.test/path?key=x HTTP/1.1\r\nHost: ignored.test\r\nTransfer-Encoding: chunked\r\nConnection: X-Hop\r\nX-Hop: gone\r\nTrailer: X-End\r\n\r\n3\r\nabc\r\n2\r\nde\r\n0\r\nX-End: yes\r\n\r\n";
    test.send(&[request.as_slice(), GET].concat());
    let response = String::from_utf8(test.read()).unwrap();
    assert_eq!(response.matches("HTTP/1.1 200 ").count(), 2, "{response}");
    assert_eq!(
        test.site.log[0],
        (
            "/path?key=x".into(),
            5,
            vec![("X-End".into(), b"yes".to_vec())]
        )
    );
    assert_eq!(test.site.log[1], ("/hello".into(), 0, vec![]));
}

#[test]
fn full_server_leaves_the_next_connection_in_the_backlog() {
    let mut test = Test::new();
    test.send(PART);
    let second = open(&mut test.net);
    test.move_data();
    assert_eq!(test.net.tcp_mut(&second).send(GET), Ok(GET.len()));
    test.move_data();
    assert_eq!(test.server.connections(), 1);
    assert_eq!(test.site.log.len(), 0);
    test.net.abort(test.peer.clone()).unwrap();
    test.peer = second;
    let answer = test.read();
    assert!(answer.starts_with(b"HTTP/1.1 200 "), "{answer:?}");
    assert_eq!(test.site.log.len(), 1);
}

#[test]
fn idle_deadline_is_absolute_and_closes_the_write_side() {
    let mut test = Test::new();
    let deadline = test.server.wake().unwrap().0;
    assert_eq!(deadline, 67_000_000);
    test.us = deadline as i64 - 1;
    test.move_data();
    assert!(test.net.tcp(&test.peer).status().unwrap().may_recv);
    test.us += 1;
    test.move_data();
    assert!(!test.net.tcp(&test.peer).status().unwrap().may_recv);
    assert_eq!(test.site.log.len(), 0);
}

#[test]
fn close_follows_the_last_http_bytes() {
    let mut test = Test::new();
    test.send(b"GET /bye HTTP/1.1\r\nHost: local.test\r\nConnection: close\r\n\r\n");
    let response = String::from_utf8(test.read()).unwrap();
    assert!(response.contains("Connection: close\r\n"));
    assert!(response.ends_with("saved"));
    assert!(!test.net.tcp(&test.peer).status().unwrap().may_recv);
    test.net.close(test.peer.clone()).unwrap();
    test.move_data();
    assert_eq!(test.server.connections(), 0);
}

#[test]
fn a_reset_while_a_completed_request_waits_cancels_it() {
    let mut test = Test::new();
    assert_eq!(test.net.tcp_mut(&test.peer).send(GET), Ok(GET.len()));
    test.net
        .poll(Instant::from_micros(test.us), &mut test.device);
    while test.device.queued() > 0 {
        test.net
            .poll(Instant::from_micros(test.us), &mut test.device);
    }
    let budget = NonZeroUsize::new(32).unwrap();
    let now = Time(test.us as u64);
    for _ in 0..2 {
        assert!(matches!(
            test.server.drive(now, &mut test.net, &test.site, budget),
            Ok(Turn::Request(_))
        ));
    }
    test.net.abort(test.peer.clone()).unwrap();
    test.net
        .poll(Instant::from_micros(test.us), &mut test.device);
    while test.device.queued() > 0 {
        test.net
            .poll(Instant::from_micros(test.us), &mut test.device);
    }
    test.move_data();
    assert_eq!(test.site.log.len(), 0);
    assert_eq!(test.server.connections(), 0);
}

#[test]
fn paused_upload_closes_on_its_deadline_without_a_site_commit() {
    let mut test = Test::new();
    test.site.paused = true;
    test.send(PART);
    let due = test.server.wake().unwrap();
    assert_eq!(due.0, 67_000_000);
    test.us = due.0 as i64;
    test.move_data();
    assert!(!test.net.tcp(&test.peer).status().unwrap().may_recv);
    assert_eq!(test.site.log.len(), 0);
}

#[test]
fn a_truncated_upload_is_discarded() {
    let mut test = Test::new();
    test.send(PART);
    test.net.tcp_mut(&test.peer).shutdown().unwrap();
    test.move_data();
    assert_eq!(test.site.log.len(), 0);
}

#[test]
fn zero_capacity_is_rejected_before_taking_the_listener() {
    let mut test = Test::new();
    let listener = test
        .net
        .listen(81, 1, TcpBuffers::new(), TcpOptions::new())
        .unwrap();
    let limits = |count| {
        NonZeroUsize::new(count).map(|connections| Limits {
            connections,
            ..Limits::default()
        })
    };
    assert!(limits(0).is_none());
    let server = Server::<Store>::http1(listener, limits(1).unwrap());
    server.abort(&mut test.net);
    let reopened = test
        .net
        .listen(81, 1, TcpBuffers::new(), TcpOptions::new())
        .unwrap();
    test.net.close(reopened).unwrap();
}

#[test]
fn a_paused_site_fills_the_tcp_window_then_the_same_upload_finishes() {
    use fictionet_net::error::SendError;
    const TOTAL: usize = 500_000;
    let mut t = Test::new();
    t.site.paused = true;
    t.send(
        format!("POST /save HTTP/1.1\r\nHost: local.test\r\nContent-Length: {TOTAL}\r\n\r\n")
            .as_bytes(),
    );
    let data = [5; 8192];
    let mut sent = 0;
    for _ in 0..96 {
        match t.net.tcp_mut(&t.peer).send(&data) {
            Ok(n) => sent += n,
            Err(SendError::WouldBlock) => (),
            err => panic!("{err:?}"),
        }
        t.us += 50_000;
        t.move_data();
    }
    assert!(sent >= 65_536 && sent <= 2 * 65_536 + data.len(), "{sent}");
    assert_eq!(
        t.net.tcp_mut(&t.peer).send(&data),
        Err(SendError::WouldBlock)
    );
    assert_eq!(t.site.log, []);
    t.site.paused = false;
    for _ in 0..96 {
        t.us += 50_000;
        t.move_data();
        if sent == TOTAL {
            break;
        }
        let left = (TOTAL - sent).min(data.len());
        match t.net.tcp_mut(&t.peer).send(&data[..left]) {
            Ok(n) => sent += n,
            Err(SendError::WouldBlock) => (),
            err => panic!("{err:?}"),
        }
    }
    assert_eq!(sent, TOTAL);
    assert!(t.read().ends_with(b"saved"));
    assert_eq!(t.site.log, [("/save".into(), TOTAL, vec![])]);
}

#[test]
fn several_chunk_events_behind_a_paused_piece_cannot_suspend_the_deadline() {
    let mut test = Test::new();
    test.site.paused = true;
    test.send(b"POST /save HTTP/1.1\r\nHost: local.test\r\nTransfer-Encoding: chunked\r\n\r\n1\r\na\r\n1\r\nb\r\n1\r\nc\r\n");
    test.us += 60_000_000;
    test.move_data();
    assert!(!test.net.tcp(&test.peer).status().unwrap().may_recv);
    assert_eq!(test.site.log.len(), 0);
}

#[test]
fn excess_upload_credit_aborts_only_that_socket() {
    let mut t = Test::new();
    t.site.overcount = true;
    assert_eq!(t.net.tcp_mut(&t.peer).send(PART), Ok(PART.len()));
    let mut rejected = false;
    for _ in 0..32 {
        t.net.poll(Instant::from_micros(t.us), &mut t.device);
        match t
            .server
            .drive(Time(t.us as u64), &mut t.net, &t.site, NonZeroUsize::MIN)
        {
            Err(fictionet_web::Error::Body) => {
                rejected = true;
                break;
            }
            Ok(Turn::More | Turn::Idle) => {}
            Ok(Turn::Request(_)) => panic!("dispatched an invalid upload"),
            Err(e) => panic!("unexpected failure {e}"),
        }
    }
    assert!(rejected);
    assert_eq!(t.server.connections(), 0);
    assert_eq!(t.site.log.len(), 0);
    t.site.overcount = false;
    t.peer = open(&mut t.net);
    t.move_data();
    t.send(GET);
    assert_eq!(t.site.log.len(), 1);
    assert_eq!(t.site.log[0].0, "/hello");
}

#[test]
fn rejection_at_the_head_or_partway_through_content_discards_the_upload() {
    let mut head = Test::new();
    head.send(b"POST /deny HTTP/1.1\r\nHost: local.test\r\nContent-Length: 6\r\n\r\ndenied");
    assert!(head.read().starts_with(b"HTTP/1.1 401 "));
    assert_eq!(head.site.log.len(), 0);

    let mut body = Test::new();
    body.send(PART);
    body.send(b"!stop");
    assert!(body.read().starts_with(b"HTTP/1.1 413 "));
    assert_eq!(body.site.log.len(), 0);
}

#[test]
fn a_long_location_is_encoded_in_full() {
    let mut t = Test::new();
    t.send(b"GET /go HTTP/1.1\r\nHost: local.test\r\n\r\n");
    let wire = String::from_utf8(t.read()).unwrap();
    assert!(wire.starts_with("HTTP/1.1 303 "));
    assert!(wire.contains(&format!("\r\nLocation: /{}\r\n", "x".repeat(3000))));
    assert_eq!(t.site.log.len(), 1);
}

#[test]
fn a_lost_listener_is_reported_on_every_poll() {
    let mut test = Test::new();
    let listener = test
        .net
        .listen(82, 1, TcpBuffers::new(), TcpOptions::new())
        .unwrap();
    let mut server = Server::<Store>::http1(listener.clone(), Limits::default());
    test.net.close(listener).unwrap();
    for _ in 0..2 {
        let turn = server.drive(Time(0), &mut test.net, &test.site, NonZeroUsize::MIN);
        assert!(matches!(turn, Err(fictionet_web::Error::Transport)));
    }
}
