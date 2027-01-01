//! Read a delivery and send a reply on one HTTP/1.1 connection.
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
use fictionet_web_app_webmail::Webmail;

const ORIGIN: Origin<'_> = Origin {
    scheme: Scheme::Http,
    host: "mail.test",
    port: 80,
};
const EPOCH: i64 = 1_798_000_000;

/// Stream each POST with unknown length. The first cuts put the percent
/// sign and the two digits of the login address escape in separate chunks.
#[derive(Debug)]
struct Form {
    bytes: Option<Bytes>,
    cut: usize,
}

impl Body for Form {
    fn remaining(&self) -> Option<u64> {
        self.bytes.is_none().then_some(0)
    }

    fn next(&mut self, limit: NonZeroUsize) -> Option<Bytes> {
        let cuts = [12, 1, 1, 5, 3, 7, 2];
        let size = NonZeroUsize::new(cuts[self.cut % cuts.len()]).unwrap();
        self.cut += 1;
        self.bytes.as_mut()?.next(size.min(limit))
    }
}

struct Page {
    status: u16,
    fields: Vec<Field>,
    text: String,
}

impl Page {
    fn field(&self, name: &str) -> &str {
        let mut lines = self
            .fields
            .iter()
            .filter(|(k, _)| k.eq_ignore_ascii_case(name));
        let (_, value) = lines.next().unwrap_or_else(|| panic!("missing {name}"));
        assert!(lines.next().is_none(), "duplicate {name}");
        std::str::from_utf8(value).unwrap()
    }
}

struct Browser {
    net: OwnedNet,
    device: Loopback,
    server: Server<Webmail>,
    site: Webmail,
    client: Client<Form>,
    peer: Option<Endpoint>,
    ms: u32,
}

impl Browser {
    fn new(site: Webmail) -> Self {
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
        Self {
            net,
            device,
            server: Server::http1(listener, limits),
            site,
            client: Client::http1(Time(0), stream, ORIGIN, limits).unwrap(),
            peer: None,
            ms: 0,
        }
    }

    fn outgoing(path: &str, cookie: Option<&str>, form: Option<&str>) -> Outgoing<Form> {
        let mut fields = Vec::new();
        if let Some(cookie) = cookie {
            fields.push(("Cookie".into(), cookie.as_bytes().to_vec()));
        }
        if form.is_some() {
            fields.push((
                "Content-Type".into(),
                b"application/x-www-form-urlencoded".to_vec(),
            ));
        }
        Outgoing {
            method: if form.is_some() { "POST" } else { "GET" }.into(),
            path_and_query: path.into(),
            fields,
            body: Form {
                bytes: form.map(|text| Bytes::new(Shared::from(text.as_bytes().to_vec()))),
                cut: 0,
            },
        }
    }

    fn request(&mut self, path: &str, cookie: Option<&str>, form: Option<&str>) -> Page {
        let request = Self::outgoing(path, cookie, form);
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
                assert!(!answered, "two calls for {path}");
                assert_eq!(call.origin(), ORIGIN);
                let peer = call.peer();
                assert_eq!(peer, *self.peer.get_or_insert(peer));
                let visit = Visit {
                    user: None,
                    unix_seconds: EPOCH + i64::from(self.ms / 1000),
                    random: std::array::from_fn(|i| {
                        self.ms.to_le_bytes()[i % 4] ^ u8::try_from(i).unwrap()
                    }),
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
                        text: String::from_utf8(body).unwrap(),
                    };
                }
                other => panic!("unexpected response to {path}: {other:?}"),
            }
        }
        panic!("incomplete response to {path}");
    }
}

#[test]
fn a_browser_replies_to_a_delivery_and_the_sent_copy_matches_the_smtp_message() {
    let mut site = Webmail::default();
    let bob = "bob@second.test";
    site.add_account(bob, "garden").unwrap();
    let mail = b"From: alice@first.test\r\nSubject: Red tulips\r\nMessage-ID: <t1@first.test>\r\n\r\nThe bulbs arrived today.\r\n";
    let mut incoming = super::delivery::envelope(&[bob]);
    incoming.bytes = mail.to_vec();
    super::delivery::deliver(
        &mut site,
        incoming,
        fictionet_engine_smtp::Transfer::Data,
        3,
    );
    assert_eq!(site.inbox(bob).next().unwrap().uid, 1);
    super::imap::check_first_message(&site, bob, "garden", mail);
    let mut browser = Browser::new(site);

    let login = browser.request("/login", None, None);
    assert_eq!(login.status, 200);
    assert!(login.text.contains("password"));
    let credentials = "address=bob%40second.test&password=garden";
    let redirect = browser.request("/login", None, Some(credentials));
    assert_eq!(redirect.status, 303);
    assert_eq!(redirect.field("Location"), "/");
    let session = redirect.field("Set-Cookie").split(';').next().unwrap();
    let key = session.strip_prefix("mail_session=").unwrap();
    assert_ne!(key, "");
    let cookie = Some(session);

    let inbox = browser.request(redirect.field("Location"), cookie, None);
    assert_eq!(inbox.status, 200);
    assert!(inbox.text.contains("Red tulips"));
    assert!(inbox.text.contains("/message/1"));
    assert!(!browser.site.letter(bob, 1).unwrap().seen);
    let letter = browser.request("/message/1", cookie, None);
    assert_eq!(letter.status, 200);
    assert!(letter.text.contains("The bulbs arrived today."));
    assert!(browser.site.letter(bob, 1).unwrap().seen);
    let (_, form) = letter.text.split_once("action=\"/send\"").unwrap();
    let (form, _) = form.split_once("</form>").unwrap();
    let (_, value) = form
        .split_once("<input type=\"hidden\" name=\"csrf\" value=\"")
        .unwrap();
    let (csrf, _) = value.split_once('"').unwrap();
    assert_ne!(csrf, "");
    assert_ne!(csrf, key);

    let reply = format!(
        "to=alice%40first.test&subject=Re%3A+Red+tulips&text=Thanks&reply_to=1&csrf={csrf}"
    );
    let sent = browser.request("/send", cookie, Some(&reply));
    assert_eq!(sent.status, 303);
    assert_eq!(sent.field("Location"), "/sent");
    let folder = browser.request(sent.field("Location"), cookie, None);
    assert_eq!(folder.status, 200);
    assert!(folder.text.contains("Re: Red tulips"));

    check_return_delivery(browser.site, bob);
}

fn check_return_delivery(mut site: Webmail, bob: &str) {
    let outgoing = site.give_mail().unwrap();
    assert_eq!(outgoing.mail.from, bob);
    assert_eq!(outgoing.recipients.len(), 1);
    assert_eq!(outgoing.recipients[0].to, "alice@first.test");
    let message = std::str::from_utf8(&outgoing.bytes).unwrap();
    let (headers, text) = message.split_once("\r\n\r\n").unwrap();
    assert!(
        headers
            .lines()
            .any(|line| line == "In-Reply-To: <t1@first.test>")
    );
    assert_eq!(text, "Thanks\r\n");
    assert_eq!(site.letter(bob, 2).unwrap().raw.as_ref(), outgoing.bytes);
    assert!(site.give_mail().is_none());
    let mut original = Webmail::default();
    original.add_account("alice@first.test", "sample").unwrap();
    super::delivery::deliver(
        &mut original,
        outgoing,
        fictionet_engine_smtp::Transfer::Chunks(37),
        11,
    );
    super::imap::check_first_message(
        &original,
        "alice@first.test",
        "sample",
        site.letter(bob, 2).unwrap().raw.as_ref(),
    );
}
