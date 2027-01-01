//! The other end is a TCP stream. Inspect the actual request and control
//! exactly when each part of the response arrives.
use core::num::NonZeroUsize;

use fictionet_core::{Address, Cidr, Time};
use fictionet_net::address::HardwareAddress;
use fictionet_net::error::RecvError;
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet, Secrets, TcpStream};
use fictionet_web::{
    Body, Bytes, Client, Error, Limits, Origin, Outgoing, Progress, Response, Scheme, Shared,
};

const ORIGIN: Origin<'_> = Origin {
    scheme: Scheme::Http,
    host: "example.test",
    port: 8080,
};

fn bytes(value: &[u8]) -> Bytes {
    Bytes::new(Shared::from(value.to_vec()))
}

fn post<B>(body: B) -> Outgoing<B> {
    Outgoing {
        method: "POST".into(),
        path_and_query: "/in%2Fbox?q=5&q=1".into(),
        fields: vec![("Expect".into(), b"100-continue".to_vec())],
        body,
    }
}

struct Pair<B: Body> {
    net: OwnedNet,
    device: Loopback,
    now: Time,
    client: Client<B>,
    peer: TcpStream,
}

impl<B: Body> Pair<B> {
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
        let address = Address::V4([10, 0, 0, 1]);
        net.set_ip_addrs(&[Cidr::new(address, 24).unwrap()])
            .unwrap();
        let mut listener = net
            .listen(8080, 1, TcpBuffers::new(), TcpOptions::new())
            .unwrap();
        let stream = net
            .connect(
                (address, 8080),
                LocalPort::Any,
                TcpBuffers::new(),
                TcpOptions::new(),
            )
            .unwrap();
        let now = Time(7_000_000);
        let client = Client::http1(now, stream, ORIGIN, Limits::default()).unwrap();
        for _ in 0..16 {
            net.poll(Instant::from_micros(now.0 as i64), &mut device);
            if let Some(peer) = net.accept(&mut listener).unwrap() {
                net.close(listener).unwrap();
                return Self {
                    net,
                    device,
                    now,
                    client,
                    peer,
                };
            }
        }
        panic!("TCP handshake did not complete");
    }

    fn step(&mut self) {
        let now = Instant::from_micros(self.now.0 as i64);
        self.net.poll(now, &mut self.device);
        let progress = self
            .client
            .drive(self.now, &mut self.net, NonZeroUsize::MIN)
            .unwrap();
        // TCP can need its delayed ACK timer between the parts of a chunk.
        if progress == Progress::Idle
            && self.device.queued() == 0
            && let Some(due) = self.net.poll_at(now)
        {
            let due = Time(due.total_micros().max(0) as u64);
            self.now = self.now.max(self.client.wake().map_or(due, |t| t.min(due)));
        }
    }

    fn read(&mut self, end: &[u8]) -> Vec<u8> {
        let mut received = Vec::new();
        for _ in 0..128 {
            self.step();
            let mut out = [0; 8192];
            match self.net.tcp_mut(&self.peer).recv(&mut out) {
                Ok(n) => received.extend_from_slice(&out[..n]),
                Err(RecvError::WouldBlock) => {}
                result => panic!("failed to read request: {result:?}"),
            }
            if received.ends_with(end) {
                return received;
            }
        }
        panic!(
            "incomplete request: {:?}",
            String::from_utf8_lossy(&received)
        );
    }

    fn send(&mut self, data: &[u8]) {
        assert_eq!(self.net.tcp_mut(&self.peer).send(data), Ok(data.len()));
    }

    fn event(&mut self) -> Response {
        for _ in 0..128 {
            self.step();
            if let Some(event) = self.client.give_above() {
                return event;
            }
        }
        panic!("missing response event");
    }
}

#[derive(Clone, Debug)]
struct Chunks(Option<Bytes>);

impl Body for Chunks {
    fn remaining(&self) -> Option<u64> {
        None
    }
    fn next(&mut self, _: NonZeroUsize) -> Option<Bytes> {
        self.0.take()
    }
}

#[test]
fn continue_releases_a_chunked_upload_and_trailers_follow_the_content() {
    let mut pair = Pair::<Chunks>::new();
    let request = post(Chunks(Some(bytes(b"abc"))));
    let id = pair.client.take_above(pair.now, request).unwrap();
    assert_eq!(pair.read(b"\r\n\r\n"), b"POST /in%2Fbox?q=5&q=1 HTTP/1.1\r\nHost: example.test:8080\r\nTransfer-Encoding: chunked\r\nExpect: 100-continue\r\n\r\n");
    pair.send(b"HTTP/1.1 100 Continue\r\n\r\n");
    assert!(matches!(pair.event(), Response::Interim { id: i, status: 100, .. } if i == id));
    assert_eq!(pair.read(b"0\r\n\r\n"), b"3\r\nabc\r\n0\r\n\r\n");
    pair.send(b"HTTP/1.1 200 OK\r\nSet-Cookie: one=1\r\nSet-Cookie: two=2\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nhi\r\n0\r\nX-Sum: \xff\r\n\r\n");
    let Response::Head {
        id: i,
        status: 200,
        fields,
    } = pair.event()
    else {
        panic!("expected a final head");
    };
    assert_eq!(i, id);
    assert_eq!(fields.len(), 2);
    assert!(
        fields
            .iter()
            .all(|(name, _)| name.eq_ignore_ascii_case("set-cookie"))
    );
    assert_eq!(fields[0].1, b"one=1");
    assert_eq!(fields[1].1, b"two=2");
    let mut reply = Vec::new();
    loop {
        match pair.event() {
            Response::Content { id: i, bytes } if i == id => reply.extend_from_slice(bytes.bytes()),
            Response::End { id: i, trailers } if i == id => {
                assert_eq!(trailers.len(), 1);
                assert!(trailers[0].0.eq_ignore_ascii_case("x-sum"));
                assert_eq!(trailers[0].1, b"\xff");
                break;
            }
            event => panic!("unexpected event: {event:?}"),
        }
    }
    assert_eq!(reply, b"hi");
    assert!(pair.client.room_above());
}

#[test]
fn the_wait_ends_at_the_deadline_and_a_refused_request_can_be_given_again() {
    let mut pair = Pair::<Bytes>::new();
    let sent = pair.now;
    let id = pair
        .client
        .take_above(pair.now, post(bytes(b"abc")))
        .unwrap();
    pair.read(b"\r\n\r\n");
    let wake = pair.client.wake().unwrap();
    assert_eq!(wake, Time(sent.0 + Limits::default().continue_wait));
    let item = post(bytes(b"def"));
    let saved = item.body.bytes().as_ptr();
    let (reason, item) = pair.client.take_above(Time(u64::MAX), item).unwrap_err();
    assert_eq!(reason, Error::Busy);
    assert_eq!(saved, item.body.bytes().as_ptr());
    assert_eq!(pair.client.wake(), Some(wake));
    pair.now = Time(wake.0 - 1);
    pair.step();
    assert_eq!(pair.client.wake(), Some(wake));
    assert_eq!(pair.net.tcp(&pair.peer).status().unwrap().recv_queue, 0);
    pair.now = wake;
    assert_eq!(pair.read(b"abc"), b"abc");
    pair.send(b"HTTP/1.1 204 No Content\r\n\r\n");
    assert!(matches!(pair.event(), Response::Head { id: i, status: 204, .. } if i == id));
    assert!(matches!(pair.event(), Response::End { id: i, .. } if i == id));
    let second = pair.client.take_above(pair.now, item).unwrap();
    assert_ne!(second, id);
    pair.read(b"\r\n\r\n");
    pair.send(b"HTTP/1.1 100 Continue\r\n\r\n");
    assert!(matches!(pair.event(), Response::Interim { id: i, .. } if i == second));
    assert_eq!(pair.read(b"def"), b"def");
}

#[test]
fn the_caller_cannot_change_the_authority_or_inject_framing() {
    let mut pair = Pair::<Bytes>::new();
    for name in [
        "HOST",
        "content-LENGTH",
        "Connection",
        "Transfer-Encoding",
        "Upgrade",
    ] {
        let mut request = post(bytes(b"abc"));
        request.fields.push((name.into(), b"0".to_vec()));
        let (reason, request) = pair.client.take_above(pair.now, request).unwrap_err();
        assert_eq!(reason, Error::Invalid);
        assert_eq!(request.body.bytes(), b"abc");
        assert!(pair.client.room_above());
    }
    let mut request = post(bytes(b"abc"));
    request
        .fields
        .push(("X-Field".into(), b"ok\r\nContent-Length: 12".to_vec()));
    assert!(pair.client.take_above(pair.now, request).is_err());
    let mut request = post(bytes(b"abc"));
    request.fields.push(("Cookie".into(), vec![b'a'; 3000]));
    pair.client.take_above(pair.now, request).unwrap();
    let actual = pair.read(b"\r\n\r\n");
    assert!(actual.ends_with(&[vec![b'a'; 3000], b"\r\n\r\n".to_vec()].concat()));
}

#[test]
fn a_truncated_reply_fails_once_and_is_never_replayed() {
    let mut pair = Pair::<Bytes>::new();
    let mut request = post(bytes(b"abc"));
    request.fields.clear();
    let id = pair.client.take_above(pair.now, request).unwrap();
    pair.read(b"abc");
    pair.send(b"HTTP/1.1 200 OK\r\nContent-Length: 20\r\n\r\npart");
    pair.net.tcp_mut(&pair.peer).shutdown().unwrap();
    assert!(matches!(pair.event(), Response::Head { id: i, .. } if i == id));
    assert!(
        matches!(pair.event(), Response::Content { id: i, bytes } if i == id && bytes.bytes() == b"part")
    );
    assert!(matches!(pair.event(), Response::Failed { id: i, .. } if i == id));
    for _ in 0..16 {
        pair.step();
        assert!(pair.client.give_above().is_none());
    }
    assert!(pair.client.is_closed());
    assert!(!pair.client.room_above());
}

#[test]
fn a_reset_during_the_continue_wait_is_terminal() {
    let mut pair = Pair::<Bytes>::new();
    let id = pair
        .client
        .take_above(pair.now, post(bytes(b"abc")))
        .unwrap();
    pair.read(b"\r\n\r\n");
    pair.net.abort(pair.peer.clone()).unwrap();
    assert!(matches!(pair.event(), Response::Failed { id: i, .. } if i == id));
    assert!(!pair.client.room_above());
}

#[derive(Debug)]
struct Unread;

impl Body for Unread {
    fn remaining(&self) -> Option<u64> {
        Some(1_000_000)
    }

    fn next(&mut self, _: NonZeroUsize) -> Option<Bytes> {
        panic!("the peer stopped this upload before Continue")
    }
}

#[test]
fn an_early_final_response_stops_the_source_and_reports_the_actual_response() {
    let mut pair = Pair::<Unread>::new();
    let id = pair.client.take_above(pair.now, post(Unread)).unwrap();
    pair.read(b"\r\n\r\n");
    pair.send(b"HTTP/1.1 417 Expectation Failed\r\nConnection: close\r\nContent-Length: 0\r\n\r\n");
    assert!(matches!(pair.event(), Response::Head { id: i, status: 417, .. } if i == id));
    assert!(matches!(pair.event(), Response::End { id: i, .. } if i == id));
    assert!(!pair.client.room_above());
    for _ in 0..16 {
        pair.step();
        assert!(pair.client.give_above().is_none());
    }
    assert!(pair.client.is_closed());
}

#[test]
fn closing_waits_for_the_answer_and_releases_the_handle() {
    let mut pair = Pair::<Bytes>::new();
    let request = Outgoing {
        method: "HEAD".into(),
        path_and_query: "/".into(),
        fields: vec![],
        body: bytes(b""),
    };
    let id = pair.client.take_above(pair.now, request.clone()).unwrap();
    pair.client.close(pair.now);
    assert_eq!(
        pair.client.take_above(pair.now, request).unwrap_err().0,
        Error::Closed
    );
    assert_eq!(
        pair.read(b"\r\n\r\n"),
        b"HEAD / HTTP/1.1\r\nHost: example.test:8080\r\n\r\n"
    );
    pair.send(b"HTTP/1.1 200 OK\r\nContent-Length: 15\r\n\r\n");
    assert!(matches!(pair.event(), Response::Head { id: i, .. } if i == id));
    assert!(matches!(pair.event(), Response::End { id: i, .. } if i == id));
    pair.net.tcp_mut(&pair.peer).shutdown().unwrap();
    for _ in 0..32 {
        pair.step();
        if pair.client.is_closed() {
            break;
        }
    }
    assert!(pair.client.is_closed());
    assert!(pair.client.wake().is_none());
}

#[test]
fn an_unsupported_transfer_coding_fails_the_request_before_delivering_content() {
    let mut pair = Pair::<Bytes>::new();
    pair.client
        .take_above(
            pair.now,
            Outgoing {
                method: "GET".into(),
                path_and_query: "/".into(),
                fields: vec![],
                body: bytes(b""),
            },
        )
        .unwrap();
    pair.read(b"\r\n\r\n");
    pair.send(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip, chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\n");
    assert!(matches!(
        pair.event(),
        Response::Failed {
            reason: Error::Protocol,
            ..
        }
    ));
    assert!(!pair.client.room_above());
}
