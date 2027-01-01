//! A verifying TLS client across Fictionet TCP, with cuts inside records.
#![cfg(feature = "rustls")]

#[path = "https/config.rs"]
mod config;

use fictionet_core::{Address, Cidr, Time};
use fictionet_net::{
    Net, OwnedNet, Secrets, TcpStream,
    address::HardwareAddress,
    phy::{Loopback, Medium},
    socket::{
        LocalPort,
        tcp::{TcpBuffers, TcpOptions},
    },
    time::Instant,
};
use fictionet_web::{
    Bytes, Field, Https, Limits, Reply, Request, Scheme, Server, Shared, Site, Turn, Visit,
};
use rustls::ClientConnection;
use std::{
    io::{ErrorKind, Read, Write},
    num::NonZeroUsize,
    sync::Arc,
};

#[derive(Default)]
struct Echo {
    hosts: Vec<String>,
    paused: bool,
}
impl Site for Echo {
    type Upload = Vec<u8>;
    type Body = Bytes;
    fn begin(&self, r: Request<'_>) -> Result<Self::Upload, Reply<Bytes>> {
        assert_eq!(r.origin.scheme, Scheme::Https);
        assert_eq!(r.origin.port, 443);
        Ok(Vec::new())
    }
    fn receive(&self, pending: &mut Self::Upload, data: &[u8]) -> Result<usize, Reply<Bytes>> {
        if self.paused {
            return Ok(0);
        }
        let n = data.len().min(311);
        pending.extend_from_slice(&data[..n]);
        Ok(n)
    }
    fn finish(
        &mut self,
        r: Request<'_>,
        upload: Self::Upload,
        _: &[Field],
        _: Visit<'_>,
    ) -> Reply<Bytes> {
        self.hosts.push(r.origin.host.to_owned());
        Reply {
            status: 200,
            fields: vec![],
            body: Bytes::new(Shared::from(upload)),
        }
    }
}

struct Pair {
    net: OwnedNet,
    device: Loopback,
    server: Server<Echo, Https>,
    site: Echo,
    stream: TcpStream,
    client: ClientConnection,
    received: Vec<u8>,
    time: u64,
    ended: bool,
}

impl Pair {
    fn new(host: &'static str, protocols: &[&[u8]]) -> Self {
        let (server, mut client, _) = config::configs("first.test");
        client.alpn_protocols = protocols.iter().map(|s| s.to_vec()).collect();
        let client = ClientConnection::new(Arc::new(client), host.try_into().unwrap()).unwrap();
        let mut device = Loopback::new(Medium::Ip);
        let mut net = Net::builder(
            HardwareAddress::Ip,
            Secrets {
                tcp_sequence_numbers: [1; 32],
                tcp_ports: [2; 32],
                udp_ports: [3; 32],
                ipv4_identifications: [4; 32],
                neighbor_times: [5; 32],
                duplicate_address_nonces: [6; 32],
            },
        )
        .build(&mut device, Instant::ZERO)
        .unwrap();
        let ip = Address::V4([10, 0, 0, 1]);
        net.set_ip_addrs(&[Cidr::new(ip, 24).unwrap()]).unwrap();
        let listener = net
            .listen(443, 1, TcpBuffers::new(), TcpOptions::new())
            .unwrap();
        let server = Server::https(listener, server, Limits::default());
        let stream = net
            .connect(
                (ip, 443),
                LocalPort::Any,
                TcpBuffers::new(),
                TcpOptions::new(),
            )
            .unwrap();
        Self {
            net,
            device,
            server,
            site: Echo::default(),
            stream,
            client,
            received: vec![],
            time: 0,
            ended: false,
        }
    }

    fn exchange(&mut self) -> Result<(), rustls::Error> {
        let mut tcp = self.net.tcp_mut(&self.stream);
        let status = tcp.status().unwrap();
        if status.can_send && self.client.wants_write() {
            let room = tcp.reserve().unwrap();
            let cap = room.len().min(157);
            let mut output = &mut room[..cap];
            let n = self.client.write_tls(&mut output).unwrap();
            tcp.commit(n).unwrap();
        }
        if status.can_recv {
            let data = tcp.peek(131).unwrap();
            let n = self.client.read_tls(&mut &data[..]).unwrap();
            tcp.consume(n).unwrap();
            self.ended |= self.client.process_new_packets()?.peer_has_closed();
            let mut buf = [0; 1000];
            loop {
                match self.client.reader().read(&mut buf) {
                    Ok(0) => break,
                    Ok(n) => self.received.extend_from_slice(&buf[..n]),
                    Err(e) if e.kind() == ErrorKind::WouldBlock => break,
                    Err(e) => panic!("{e}"),
                }
            }
        }
        Ok(())
    }

    fn turn(&mut self) -> Result<(), rustls::Error> {
        self.time += 100;
        self.net
            .poll(Instant::from_micros(self.time as i64), &mut self.device);
        self.exchange()?;
        if let Turn::Request(request) = self
            .server
            .drive(
                Time(self.time),
                &mut self.net,
                &self.site,
                NonZeroUsize::new(8).unwrap(),
            )
            .unwrap()
        {
            assert_eq!(request.origin().scheme, Scheme::Https);
            request.answer(
                &mut self.site,
                Visit {
                    unix_seconds: 1,
                    random: [3; 32],
                    user: None,
                },
            );
        }
        Ok(())
    }

    fn until(&mut self, done: impl Fn(&Self) -> bool) {
        for _ in 0..10_000 {
            self.turn().unwrap();
            if done(self) {
                return;
            }
        }
        panic!("no progress after {} HTTP octets", self.received.len());
    }
}

#[test]
fn names_and_protocol_are_chosen_before_dispatch() {
    for name in ["first.test", "second.test"] {
        let mut p = Pair::new(name, &[b"h2", b"http/1.1"]);
        write!(
            p.client.writer(),
            "GET https://{name}/a HTTP/1.1\r\nHost: other.test\r\n\r\n"
        )
        .unwrap();
        p.until(|p| p.received.ends_with(b"\r\n\r\n"));
        assert_eq!(p.client.alpn_protocol(), Some(&b"http/1.1"[..]));
        assert!(p.received.starts_with(b"HTTP/1.1 200 "));
        assert_eq!(p.site.hosts, [name]);
        p.received.clear();
        p.client
            .writer()
            .write_all(b"GET / HTTP/1.1\r\nHost: other.test\r\n\r\n")
            .unwrap();
        p.until(|p| p.received.ends_with(b"\r\n\r\n"));
        assert!(p.received.starts_with(b"HTTP/1.1 421 "));
        assert_eq!(p.site.hosts, [name]);
    }
}

#[test]
fn absent_alpn_and_a_paused_upload_then_close_notify() {
    let mut p = Pair::new("first.test", &[]);
    p.site.paused = true;
    p.until(|p| !p.client.is_handshaking());
    assert_eq!(p.client.alpn_protocol(), None);
    let data = vec![b'x'; 50_000];
    write!(
        p.client.writer(),
        "POST / HTTP/1.1\r\nHost: FIRST.test\r\nConnection: close\r\nContent-Length: {}\r\n\r\n",
        data.len()
    )
    .unwrap();
    p.client.writer().write_all(&data).unwrap();
    for _ in 0..500 {
        p.turn().unwrap();
    }
    assert_eq!(p.site.hosts.len(), 0);
    assert_eq!(p.received.len(), 0);
    p.site.paused = false;
    p.until(|p| p.ended);
    assert_eq!(p.site.hosts, ["first.test"]);
    assert!(p.received.starts_with(b"HTTP/1.1 200 "));
    let start = p
        .received
        .windows(4)
        .position(|w| w == b"\r\n\r\n")
        .unwrap()
        + 4;
    assert_eq!(&p.received[start..], data);
}

#[test]
fn no_overlap_or_unknown_name_fails_before_the_site() {
    for (name, protocol) in [
        ("first.test", b"h2".as_slice()),
        ("missing.test", b"http/1.1"),
    ] {
        let mut p = Pair::new(name, &[protocol]);
        p.client
            .writer()
            .write_all(b"GET / HTTP/1.1\r\nHost: first.test\r\n\r\n")
            .unwrap();
        let result = (0..200).find_map(|_| p.turn().err());
        assert!(
            matches!(result, Some(rustls::Error::AlertReceived(_))),
            "{result:?}"
        );
        assert_eq!(p.site.hosts.len(), 0);
        assert_eq!(p.received.len(), 0);
    }
}

#[test]
fn a_client_that_never_starts_tls_releases_its_place_at_the_idle_deadline() {
    let mut p = Pair::new("first.test", &[b"http/1.1"]);
    let mut drive = |now| {
        p.net.poll(Instant::from_micros(now as i64), &mut p.device);
        let turn = p
            .server
            .drive(
                Time(now),
                &mut p.net,
                &p.site,
                NonZeroUsize::new(64).unwrap(),
            )
            .unwrap();
        assert!(!matches!(turn, Turn::Request(_)));
        (p.server.connections(), p.server.wake())
    };
    let (at, Time(deadline)) = (0..100)
        .find_map(|t| match drive(t) {
            (1, Some(wake)) => Some((t, wake)),
            _ => None,
        })
        .expect("accepted socket");
    assert_eq!(deadline, at + Limits::default().idle_timeout.unwrap());
    assert_eq!(drive(deadline - 1), (1, Some(Time(deadline))));
    assert_eq!(drive(deadline), (0, None));
    assert_eq!(p.site.hosts.len(), 0);
}
