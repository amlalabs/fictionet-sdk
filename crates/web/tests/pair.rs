//! Two independent TCP stacks and the IP packets between them, copied together.

use std::collections::VecDeque;
use std::num::NonZeroUsize;

use fictionet_core::{Address, Cidr, Endpoint, Time};
use fictionet_net::address::HardwareAddress;
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet, Secrets};
use fictionet_web::{
    Bytes, Client, Limits, Origin, Outgoing, Response, Scheme, Server, Shared, Turn, Visit,
};
use fictionet_web_app_reddit::{HOST, Reddit, Start};

const FROM: Endpoint = Endpoint::new(Address::V4([192, 0, 2, 1]), 51313);
const TO: Endpoint = Endpoint::new(Address::V4([192, 0, 2, 2]), 8080);
const ORIGIN: Origin<'_> = Origin {
    scheme: Scheme::Http,
    host: HOST,
    port: TO.port,
};

#[derive(Clone, Default)]
struct Port {
    incoming: VecDeque<Vec<u8>>,
    outgoing: VecDeque<Vec<u8>>,
    packet: Vec<u8>,
}

impl Device for Port {
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            loopback: false,
        }
    }

    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.incoming.front().map(Vec::as_slice)
    }

    fn release(&mut self) {
        self.incoming.pop_front();
    }

    fn transmit(&mut self, _: Instant, length: usize) -> Option<&mut [u8]> {
        self.packet.resize(length, 0);
        Some(&mut self.packet)
    }

    fn send(&mut self) {
        self.outgoing.push_back(std::mem::take(&mut self.packet));
    }
}

#[derive(Clone)]
struct Host {
    net: OwnedNet,
    port: Port,
}

fn host(ip: Address) -> Host {
    let mut port = Port::default();
    let secrets = Secrets {
        tcp_sequence_numbers: [1; 32],
        tcp_ports: [2; 32],
        udp_ports: [3; 32],
        ipv4_identifications: [4; 32],
        neighbor_times: [5; 32],
        duplicate_address_nonces: [6; 32],
    };
    let mut net = Net::builder(HardwareAddress::Ip, secrets)
        .tcp_capacity(2)
        .build(&mut port, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(ip, 24).unwrap()]).unwrap();
    Host { net, port }
}

#[derive(Clone)]
struct Pair {
    left: Host,
    right: Host,
    client: Client<Bytes>,
    server: Server<Reddit>,
    site: Reddit,
    ms: u32,
    status: Option<u16>,
    received: Vec<u8>,
    done: bool,
}

impl Pair {
    fn new(picture: &[u8]) -> Self {
        let mut left = host(FROM.address);
        let mut right = host(TO.address);
        let tcp = TcpBuffers::new().receive_bytes(1024).send_bytes(1024);
        let listener = right
            .net
            .listen(TO.port, 1, tcp, TcpOptions::new())
            .unwrap();
        let stream = left.net.connect(TO, FROM, tcp, TcpOptions::new()).unwrap();
        let server = Server::http1(listener, Limits::default());
        let client = Client::http1(Time(0), stream, ORIGIN, Limits::default()).unwrap();
        let mut start = Start::default();
        start.pictures.insert("kite.png".into(), picture.to_vec());
        let site = Reddit::new(start).unwrap();
        Self {
            left,
            right,
            client,
            server,
            site,
            ms: 0,
            status: None,
            received: vec![],
            done: false,
        }
    }

    fn start(&mut self, method: &str, path: &str, body: Vec<u8>) {
        self.received.clear();
        self.status = None;
        self.done = false;
        let request = Outgoing {
            method: method.into(),
            path_and_query: path.into(),
            fields: vec![],
            body: Bytes::new(Shared::from(body)),
        };
        self.client
            .take_above(Time(u64::from(self.ms) * 1000), request)
            .unwrap();
    }

    fn step(&mut self) {
        self.ms += 1;
        let at = Instant::from_millis(i64::from(self.ms));
        let now = Time(u64::from(self.ms) * 1000);
        let Host { net: left, port: a } = &mut self.left;
        let Host {
            net: right,
            port: b,
        } = &mut self.right;
        left.poll(at, a);
        right.poll(at, b);
        a.incoming.append(&mut b.outgoing);
        b.incoming.append(&mut a.outgoing);

        let budget = NonZeroUsize::new(32).unwrap();
        self.client.drive(now, left, budget).unwrap();
        if let Turn::Request(call) = self.server.drive(now, right, &self.site, budget).unwrap() {
            assert_eq!(call.origin(), ORIGIN);
            assert_eq!(call.peer(), FROM);
            call.answer(
                &mut self.site,
                Visit {
                    user: None,
                    random: [7; 32],
                    unix_seconds: 1_798_000_000,
                },
            );
        }
        match self.client.give_above() {
            None => {}
            Some(Response::Head { status, .. }) => assert_eq!(self.status.replace(status), None),
            Some(Response::Content { bytes, .. }) => self.received.extend_from_slice(bytes.bytes()),
            Some(Response::End { .. }) => self.done = true,
            event => panic!("unexpected response {event:?}"),
        }
    }

    fn until(&mut self, reached: impl Fn(&Self) -> bool) {
        for _ in 0..5000 {
            if reached(self) {
                return;
            }
            self.step();
        }
        panic!(
            "stalled at {:?} after {} bytes",
            self.status,
            self.received.len()
        );
    }

    fn finish_and_register(&mut self, picture: &[u8], user: &str) {
        self.until(|pair| pair.done);
        assert_eq!(self.status, Some(200));
        assert_eq!(self.received, picture);
        let form = format!("user={user}&passwd=a+kite+in+May");
        self.start("POST", "/post/register", form.into_bytes());
        self.until(|pair| pair.done);
        assert_eq!(self.status, Some(303));
        assert_eq!(self.site.users().len(), 1);
        assert_eq!(self.site.users()[0].name, user);
        assert_eq!(self.server.connections(), 1);
    }
}

#[test]
fn a_copy_includes_the_packets_in_flight_and_the_next_requests_can_differ() {
    let mut picture = b"\x89PNG\r\n\x1a\n".to_vec();
    picture.extend((0_u16..8192).flat_map(u16::to_be_bytes));
    let mut first = Pair::new(&picture);
    first.start("GET", "/media/kite.png", vec![]);
    // Even with options the IPv4 and TCP headers together fit in 120 bytes.
    first.until(|pair| {
        !pair.received.is_empty()
            && pair
                .left
                .port
                .incoming
                .iter()
                .any(|packet| packet.len() > 120)
    });
    assert!(first.received.len() < picture.len());
    assert_eq!(first.received, picture[..first.received.len()]);
    let mut second = first.clone();
    let queued = first.left.port.incoming.clone();
    first.finish_and_register(&picture, "ann");
    assert_eq!(second.left.port.incoming, queued);
    assert_eq!(second.site.users(), &[]);
    second.finish_and_register(&picture, "bob");
    assert!(first.site.user("bob").is_err());
    assert!(second.site.user("ann").is_err());
}
