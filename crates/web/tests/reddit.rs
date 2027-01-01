//! One persistent connection between a browser and Reddit on Fictionet TCP.

use std::num::NonZeroUsize;

use fictionet_core::{Address, Cidr, Endpoint, Time};
use fictionet_net::address::HardwareAddress;
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet, Secrets};
use fictionet_web::{
    Body, Bytes, Client, Field, Limits, Origin, Outgoing, Response, Scheme, Server, Shared, Turn,
    Visit,
};
use fictionet_web_app_reddit::{
    Action, HOST, NewCommunity, NewMessage, NewPost, NewUser, Reddit, Start,
};

const ORIGIN: Origin<'_> = Origin {
    scheme: Scheme::Http,
    host: HOST,
    port: 80,
};
const EPOCH: i64 = 1_798_000_000;

fn garden() -> Reddit {
    Reddit::new(Start {
        users: vec![
            NewUser {
                name: "ann".into(),
                password: Some("a kite in May".into()),
                ..NewUser::default()
            },
            NewUser {
                name: "bob".into(),
                ..NewUser::default()
            },
        ],
        communities: vec![NewCommunity {
            name: "garden".into(),
            title: "In the garden".into(),
            creator: "bob".into(),
            ..NewCommunity::default()
        }],
        posts: vec![NewPost {
            author: "bob".into(),
            community: "garden".into(),
            title: "The robins are back".into(),
            ..NewPost::default()
        }],
        messages: vec![NewMessage {
            from: "bob".into(),
            to: "ann".into(),
            subject: "Spring".into(),
            text: "Your tulips are up".into(),
            ..NewMessage::default()
        }],
        ..Start::default()
    })
    .unwrap()
}

/// A GET has no body. A POST streams the form in short chunks.
#[derive(Debug)]
struct Form(Option<Bytes>);

impl Body for Form {
    fn remaining(&self) -> Option<u64> {
        self.0.is_none().then_some(0)
    }

    fn next(&mut self, limit: NonZeroUsize) -> Option<Bytes> {
        self.0
            .as_mut()?
            .next(limit.min(NonZeroUsize::new(7).unwrap()))
    }
}

struct Page {
    status: u16,
    fields: Vec<Field>,
    body: String,
}

impl Page {
    fn values<'a>(&'a self, name: &'a str) -> impl Iterator<Item = &'a str> {
        self.fields
            .iter()
            .filter(move |(k, _)| k.eq_ignore_ascii_case(name))
            .map(|(_, value)| std::str::from_utf8(value).unwrap())
    }

    fn field<'a>(&'a self, name: &'a str) -> &'a str {
        let mut values = self.values(name);
        let first = values.next().unwrap_or_else(|| panic!("missing {name}"));
        assert_eq!(values.next(), None, "repeated {name}");
        first
    }
}

struct Browser {
    net: OwnedNet,
    device: Loopback,
    server: Server<Reddit>,
    site: Reddit,
    client: Client<Form>,
    peer: Option<Endpoint>,
    ms: u32,
}

impl Browser {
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
            .tcp_capacity(3)
            .build(&mut device, Instant::ZERO)
            .unwrap();
        let address = Address::V4([10, 0, 0, 1]);
        net.set_ip_addrs(&[Cidr::new(address, 24).unwrap()])
            .unwrap();
        let buffers = TcpBuffers::new().send_bytes(1024).receive_bytes(1024);
        let listener = net
            .listen(ORIGIN.port, 1, buffers, TcpOptions::new())
            .unwrap();
        let stream = net
            .connect(
                (address, ORIGIN.port),
                LocalPort::Any,
                buffers,
                TcpOptions::new(),
            )
            .unwrap();
        let limits = Limits {
            connections: NonZeroUsize::MIN,
            unix_epoch: Some(EPOCH),
            ..Limits::default()
        };
        let server = Server::http1(listener, limits);
        let client = Client::http1(Time(0), stream, ORIGIN, limits).unwrap();
        Self {
            net,
            device,
            server,
            site: garden(),
            client,
            peer: None,
            ms: 0,
        }
    }

    fn request(&mut self, path: &str, fields: &[(&str, &str)], form: Option<&str>) -> Page {
        let request = Outgoing {
            method: if form.is_some() { "POST" } else { "GET" }.into(),
            path_and_query: path.into(),
            fields: fields
                .iter()
                .map(|&(k, v)| (k.into(), v.as_bytes().to_vec()))
                .collect(),
            body: Form(form.map(|s| Bytes::new(Shared::from(s.as_bytes().to_vec())))),
        };
        let id = self
            .client
            .take_above(Time(u64::from(self.ms) * 1000), request)
            .unwrap();
        let budget = NonZeroUsize::new(32).unwrap();
        let mut head = None;
        let mut body = Vec::new();
        let mut answered = false;
        for _ in 0..5000 {
            self.ms += 1;
            let now = Time(u64::from(self.ms) * 1000);
            self.net
                .poll(Instant::from_millis(i64::from(self.ms)), &mut self.device);
            self.client.drive(now, &mut self.net, budget).unwrap();
            if let Turn::Request(call) = self
                .server
                .drive(now, &mut self.net, &self.site, budget)
                .unwrap()
            {
                assert!(!answered, "two site calls for {path}");
                assert_eq!(call.origin(), ORIGIN);
                let peer = call.peer();
                assert_eq!(peer, *self.peer.get_or_insert(peer));
                let visit = Visit {
                    user: None,
                    unix_seconds: EPOCH + i64::from(self.ms / 1000),
                    random: std::array::from_fn(|i| self.ms.to_le_bytes()[i % 4]),
                };
                call.answer(&mut self.site, visit);
                answered = true;
            }
            match self.client.give_above() {
                None => {}
                Some(Response::Head {
                    id: i,
                    status,
                    fields,
                }) if i == id => {
                    assert!(answered && head.is_none());
                    head = Some((status, fields));
                }
                Some(Response::Content { id: i, bytes }) if i == id => {
                    assert!(head.is_some());
                    body.extend_from_slice(bytes.bytes());
                }
                Some(Response::End { id: i, trailers }) if i == id => {
                    assert_eq!(trailers, []);
                    assert!(self.client.room_above());
                    assert_eq!(self.server.connections(), 1);
                    let (status, fields) = head.unwrap();
                    return Page {
                        status,
                        fields,
                        body: String::from_utf8(body).unwrap(),
                    };
                }
                other => panic!("unexpected response to {path}: {other:?}"),
            }
        }
        panic!("incomplete response to {path} after {} bytes", body.len());
    }
}

#[test]
fn a_browser_logs_in_reads_mail_and_revalidates_the_stylesheet_on_one_connection() {
    let mut browser = Browser::new();
    let feed = browser.request("/r/garden/", &[], None);
    assert_eq!(feed.status, 200);
    assert_eq!(feed.field("Content-Type"), "text/html; charset=utf-8");
    assert!(feed.body.contains("The robins are back"));
    let login = browser.request("/login", &[], None);
    assert_eq!(login.status, 200);
    assert!(login.body.contains("action=\"/post/login\""));

    assert_eq!(browser.site.events(), &[]);
    let form = "user=ann&passwd=a+kite+in+May&remember=on&dest=/message/inbox";
    let reply = browser.request(
        "/post/login",
        &[("Content-Type", "application/x-www-form-urlencoded")],
        Some(form),
    );
    assert_eq!(reply.status, 303);
    assert_eq!(reply.field("Cache-Control"), "no-store");
    assert_eq!(reply.field("Location"), "/message/inbox");
    let cookies: Vec<_> = reply.values("Set-Cookie").collect();
    assert_eq!(cookies.len(), 2);
    let session = cookies[0].split(';').next().unwrap();
    assert!(session.starts_with("reddit_session="));
    assert!(cookies[0].contains("HttpOnly"));
    let name = cookies[1].split(';').next().unwrap();
    assert_eq!(name, "reddit_username=ann");
    let inbox = browser.request(reply.field("Location"), &[("Cookie", session)], None);
    assert_eq!(inbox.status, 200);
    assert!(inbox.body.contains("Your tulips are up"));
    assert!(inbox.body.contains("Log Out"));
    let login = browser.request("/login", &[("Cookie", name)], None);
    assert!(login.body.contains("name=\"user\" value=\"ann\""));
    assert!(login.body.contains("Log In") && !login.body.contains("Log Out"));

    let listing = browser.request("/r/garden/", &[("Accept", "application/json")], None);
    assert_eq!(listing.status, 200);
    assert_eq!(
        listing.field("Content-Type"),
        "application/json; charset=UTF-8"
    );
    assert_eq!(listing.field("Vary"), "Accept");
    assert!(listing.body.contains("\"title\":\"The robins are back\""));

    let css = browser.request("/static/style.css", &[], None);
    assert_eq!(css.status, 200);
    assert_eq!(css.field("Cache-Control"), "public, max-age=3600");
    assert!(css.body.len() > 1024);
    let tag = css.field("ETag");
    let cached = browser.request("/static/style.css", &[("If-None-Match", tag)], None);
    assert_eq!(cached.status, 304);
    assert_eq!(cached.field("ETag"), tag);
    assert_eq!(cached.field("Cache-Control"), css.field("Cache-Control"));
    assert_eq!(cached.body, "");

    let (arrival, events) = browser.site.events().split_first().unwrap();
    assert_eq!(arrival.user, "ann");
    assert_eq!(arrival.action, Action::Arrive);
    assert_eq!(events.len(), 2);
    assert!(
        matches!(&events[0].action, Action::LogIn { token } if session == format!("reddit_session={token}"))
    );
    assert_eq!(events[1].action, Action::Read);
    assert!(events.iter().all(|event| event.user == "ann"));
}
