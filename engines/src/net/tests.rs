extern crate std;

use super::*;
use crate::http1::{self, Http1};
use crate::tcp::{self, Conn, Endpoint, Limits, Segment, Tcp};
use crate::tls::handshake::Handshake;
use crate::tls::{self, Tls};
use alloc::{boxed::Box, collections::VecDeque, vec, vec::Vec};
use core::net::Ipv4Addr;
use fictionet_core::{FromIter, Piece, SM, Source};
use fictionet_crypto::{Aes128Gcm, EcdsaP256Sha256, KeyExchange, P256, Sha256, Sign, X25519};
use smoltcp::time::Duration;
use std::io::{Read, Write};

type Bytes = Vec<u8>;

fn v4(last: u8) -> Address {
    Address::V4([10, 0, 0, last])
}

fn packet(to: [u8; 4], id: u16) -> Bytes {
    let mut bytes = vec![0; 20];
    bytes[0] = 0x45;
    bytes[3] = 20;
    bytes[4..6].copy_from_slice(&id.to_be_bytes());
    bytes[8] = 64;
    bytes[12..16].copy_from_slice(&[10, 0, 0, 1]);
    bytes[16..20].copy_from_slice(&to);
    let mut sum = 0u32;
    for pair in bytes.chunks(2) {
        sum += u32::from(u16::from_be_bytes([pair[0], pair[1]]));
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    let check = !(sum as u16);
    bytes[10..12].copy_from_slice(&check.to_be_bytes());
    bytes
}

fn accounted(net: &Net<Bytes>) -> bool {
    let drops = net.drops();
    net.taken()
        == net.delivered() + drops.malformed + drops.unrouted + drops.full + net.held() as u64
}

#[test]
fn every_packet_is_delivered_or_dropped_at_a_counted_place() {
    let mut net = Net::new();
    let a = net.attach(Link { delay: 3, holds: 2 });
    let b = net.attach(Link { delay: 4, holds: 2 });
    net.route(v4(1), a);
    net.route(v4(2), b);
    let mut sent = vec![
        packet([10, 0, 0, 2], 1),
        packet([10, 0, 0, 2], 2),
        packet([10, 0, 0, 2], 3),
        packet([10, 0, 0, 9], 4),
        vec![0x45, 0, 0],
        packet([10, 0, 0, 1], 5),
    ]
    .into_iter();
    net.at(a).step(Time(0), &mut FromIter(&mut sent));
    assert!(accounted(&net));
    let drops = net.drops();
    assert_eq!(drops.full, 1);
    assert_eq!(drops.unrouted, 1);
    assert_eq!(drops.malformed, 1);
    assert_eq!(net.held(), 3);
    assert!(
        net.at(b).next().is_none(),
        "nothing is due before both delays"
    );
    assert_eq!(
        net.step(Time(6), &mut FromIter(core::iter::empty())),
        Some(Time(6))
    );
    assert!(
        net.at(b).next().is_none(),
        "the far link adds its own delay"
    );
    net.step(Time(7), &mut FromIter(core::iter::empty()));
    let first = net.at(b).next();
    let second = net.at(b).next();
    assert!(net.at(b).next().is_none());
    assert_eq!(
        first.map(|p| p[5]),
        Some(1),
        "packets leave in the order taken"
    );
    assert_eq!(second.map(|p| p[5]), Some(2));
    assert_eq!(net.at(a).next().map(|p| p[5]), Some(5));
    assert!(accounted(&net));
    assert_eq!(net.held(), 0);
}

#[test]
fn a_link_that_is_not_pulled_holds_and_then_drops_and_frees_on_pull() {
    let mut net = Net::new();
    let a = net.attach(Link { delay: 0, holds: 1 });
    let b = net.attach(Link { delay: 1, holds: 1 });
    net.route(v4(2), b);
    for id in 0..5 {
        net.at(a).step(
            Time(u64::from(id)),
            &mut FromIter([packet([10, 0, 0, 2], id)].into_iter()),
        );
        assert!(accounted(&net));
    }
    assert_eq!(net.drops().full, 4);
    assert!(net.at(b).next().is_some());
    net.at(a).step(
        Time(9),
        &mut FromIter([packet([10, 0, 0, 2], 9)].into_iter()),
    );
    assert_eq!(net.drops().full, 4, "a pulled packet frees its place");
    assert!(accounted(&net));
}

#[test]
fn the_network_wakes_for_the_next_packet_due() {
    let mut net = Net::new();
    let a = net.attach(Link { delay: 2, holds: 4 });
    let b = net.attach(Link { delay: 3, holds: 4 });
    net.route(v4(2), b);
    net.at(a).step(
        Time(10),
        &mut FromIter([packet([10, 0, 0, 2], 1)].into_iter()),
    );
    net.at(a).step(
        Time(11),
        &mut FromIter([packet([10, 0, 0, 2], 2)].into_iter()),
    );
    assert_eq!(
        net.step(Time(12), &mut FromIter(core::iter::empty())),
        Some(Time(15))
    );
    assert_eq!(
        net.step(Time(15), &mut FromIter(core::iter::empty())),
        Some(Time(15))
    );
    assert_eq!(
        net.step(Time(15), &mut FromIter(core::iter::empty())),
        Some(Time(16))
    );
}

// Two hosts on the network: a page over HTTP/1 on TLS on TCP.

const PAGE: &[u8] = b"<html><body>A page served across a simulated network.</body></html>";
const RECORD: usize = 16645;

struct Seeds(u64);
impl Source<u64> for Seeds {
    fn next(&mut self) -> Option<u64> {
        self.0 = self.0.wrapping_add(1);
        Some(self.0)
    }
}

fn entropy(bytes: &mut [u8]) {
    bytes.fill(7);
}

/// Every packet that entered the network, with its time and port.
type Trace = Vec<(u64, usize, Bytes)>;

struct Tap<'a, S> {
    inner: &'a mut S,
    trace: &'a mut Trace,
    now: Time,
    port: usize,
}
impl<S: Source<Segment<Bytes>>> Source<Segment<Bytes>> for Tap<'_, S> {
    fn next(&mut self) -> Option<Segment<Bytes>> {
        let segment = self.inner.next()?;
        self.trace
            .push((self.now.0, self.port, segment.as_ref().to_vec()));
        Some(segment)
    }
}

/// The deterministic random source and key exchange the rustls client uses,
/// so two runs send the same packets.
#[derive(Debug)]
struct Fixed;
impl rustls::crypto::SecureRandom for Fixed {
    fn fill(&self, bytes: &mut [u8]) -> Result<(), rustls::crypto::GetRandomFailed> {
        bytes.fill(9);
        Ok(())
    }
}
static FIXED: Fixed = Fixed;

#[derive(Debug)]
struct Kx;
struct Offer {
    secret: <X25519 as KeyExchange>::Secret,
    offer: [u8; 32],
}
impl rustls::crypto::SupportedKxGroup for Kx {
    fn start(&self) -> Result<Box<dyn rustls::crypto::ActiveKeyExchange>, rustls::Error> {
        let (secret, offer) = X25519::offer(&mut |bytes: &mut [u8]| bytes.fill(5));
        Ok(Box::new(Offer { secret, offer }))
    }
    fn name(&self) -> rustls::NamedGroup {
        rustls::NamedGroup::X25519
    }
}
static KX: Kx = Kx;
impl rustls::crypto::ActiveKeyExchange for Offer {
    fn complete(
        self: Box<Self>,
        peer: &[u8],
    ) -> Result<rustls::crypto::SharedSecret, rustls::Error> {
        let shared = X25519::finish(&self.secret, peer)
            .map_err(|_| rustls::Error::General("key exchange".into()))?;
        Ok(rustls::crypto::SharedSecret::from(shared.as_ref()))
    }
    fn pub_key(&self) -> &[u8] {
        &self.offer
    }
    fn group(&self) -> rustls::NamedGroup {
        rustls::NamedGroup::X25519
    }
}

fn credentials() -> Result<Credentials, &'static str> {
    let (_, public) = P256::offer(&mut entropy);
    let mut der = vec![
        0x30, 0x81, 0x87, 2, 1, 0, 0x30, 0x13, 6, 7, 0x2a, 0x86, 0x48, 0xce, 0x3d, 2, 1, 6, 8,
        0x2a, 0x86, 0x48, 0xce, 0x3d, 3, 1, 7, 4, 0x6d, 0x30, 0x6b, 2, 1, 1, 4, 0x20,
    ];
    der.extend_from_slice(&[7; 32]);
    der.extend_from_slice(&[0xa1, 0x44, 3, 0x42, 0]);
    der.extend_from_slice(public.as_ref());
    let encoded = rustls::pki_types::PrivatePkcs8KeyDer::from(der.as_slice());
    let key =
        rcgen::KeyPair::from_pkcs8_der_and_sign_algo(&encoded, &rcgen::PKCS_ECDSA_P256_SHA256)
            .map_err(|_| "certificate key")?;
    let params = rcgen::CertificateParams::new(["site.test".into()]).map_err(|_| "parameters")?;
    let certificate = params.self_signed(&key).map_err(|_| "signing")?;
    let private = EcdsaP256Sha256::private(&[7; 32]).map_err(|_| "signing key")?;
    Ok((certificate.der().to_vec(), private))
}

fn browser(trust: &[u8]) -> Result<rustls::ClientConnection, &'static str> {
    let mut roots = rustls::RootCertStore::empty();
    roots
        .add(rustls::pki_types::CertificateDer::from(trust))
        .map_err(|_| "trust anchor")?;
    let mut provider = rustls::crypto::ring::default_provider();
    provider
        .cipher_suites
        .retain(|suite| suite.suite() == rustls::CipherSuite::TLS13_AES_128_GCM_SHA256);
    provider.kx_groups = vec![&KX];
    provider.secure_random = &FIXED;
    let mut config = rustls::ClientConfig::builder_with_provider(provider.into())
        .with_protocol_versions(&[&rustls::version::TLS13])
        .map_err(|_| "versions")?
        .with_root_certificates(roots)
        .with_no_client_auth();
    config.resumption = rustls::client::Resumption::disabled();
    config.enable_sni = true;
    let name = rustls::pki_types::ServerName::try_from("site.test").map_err(|_| "name")?;
    rustls::ClientConnection::new(config.into(), name).map_err(|_| "client")
}

fn limits() -> Limits {
    Limits {
        half_open: 4,
        connections: 4,
        pending_timeout: Duration::from_micros(3_000_000),
        mtu: 1500,
    }
}

type Hello = Handshake<Bytes, Sha256, X25519, EcdsaP256Sha256, fn(&mut [u8])>;

/// The site's host: TCP, then TLS (records and handshake), then HTTP/1.
struct Site {
    tcp: Tcp<Bytes, Seeds>,
    conn: Option<Conn>,
    credit: usize,
    record: Tls<Bytes, Aes128Gcm, Sha256>,
    handshake: Hello,
    arrived: Option<Piece<Bytes>>,
    sending: Option<Bytes>,
    http: Http1<Bytes, 1024>,
    replies: VecDeque<Piece<Bytes>>,
    served: bool,
}

/// The fetching host: TCP, then rustls, then a request written by hand.
struct Fetcher {
    tcp: Tcp<Bytes, Seeds>,
    conn: Option<Conn>,
    credit: usize,
    tls: rustls::ClientConnection,
    asked: bool,
    page: Bytes,
}

impl Site {
    fn new(address: Ipv4Addr, credentials: &Credentials) -> Result<Self, &'static str> {
        let (certificate, private) = credentials.clone();
        let mut record = Tls::new(vec![0; RECORD]).map_err(|_| "record")?;
        let handshake = Handshake::server(
            entropy as fn(&mut [u8]),
            private,
            certificate,
            vec![0; RECORD],
            None,
        )
        .map_err(|_| "handshake")?;
        record.step(
            Time(0),
            &mut FromIter([tls::Input::Buffer(vec![0; RECORD])].into_iter()),
        );
        let tcp = Tcp::new(address.into(), Seeds(100), limits()).ok_or("tcp")?;
        let site = Self {
            tcp,
            conn: None,
            credit: 0,
            record,
            handshake,
            arrived: None,
            sending: None,
            http: Http1::server(),
            replies: VecDeque::new(),
            served: false,
        };
        Ok(site)
    }

    fn tls(&mut self, now: Time) -> bool {
        let mut did = false;
        for _ in 0..4 {
            did |= self.record.step(now, &mut self.handshake).is_some();
            did |= self.handshake.step(now, &mut self.record).is_some();
        }
        did
    }

    /// Carries what each layer of the site gives to the next. True if
    /// anything moved.
    fn run(&mut self, now: Time) -> bool {
        let mut did = false;
        while let Some(event) = Source::<tcp::Event<Bytes>>::next(&mut self.tcp) {
            did = true;
            match event {
                tcp::Event::Request { conn, .. } => {
                    let settings = tcp::Settings::default();
                    self.tcp.step(
                        now,
                        &mut FromIter([tcp::Command::Accept { conn, settings }].into_iter()),
                    );
                }
                tcp::Event::Established { conn, .. } => {
                    self.conn = Some(conn);
                    self.tcp.step(
                        now,
                        &mut FromIter(
                            [tcp::Command::Read {
                                conn,
                                more: 1 << 20,
                            }]
                            .into_iter(),
                        ),
                    );
                }
                tcp::Event::Writable { more, .. } => self.credit = self.credit.saturating_add(more),
                tcp::Event::Data { bytes, .. } => self.arrived = Some(bytes),
                _ => {}
            }
            if self.arrived.is_some() {
                break;
            }
        }
        if let Some(bytes) = self.arrived.take() {
            let mut input = FromIter([tls::Input::Bytes(bytes)].into_iter());
            self.record.step(now, &mut input);
            match input.0.next() {
                Some(tls::Input::Bytes(left)) => self.arrived = Some(left),
                _ => did = true,
            }
        }
        did |= self.tls(now);
        if self.sending.is_none()
            && let Some(tls::Network::Bytes { bytes, length }) =
                Source::<tls::Network<Bytes>>::next(&mut self.record)
        {
            self.sending = Some(bytes[..length].to_vec());
            self.record
                .step(now, &mut FromIter([tls::Input::Buffer(bytes)].into_iter()));
            did = true;
        }
        if let (Some(conn), Some(bytes)) = (self.conn, self.sending.as_ref())
            && bytes.len() <= self.credit
        {
            self.credit -= bytes.len();
            let bytes = self.sending.take().unwrap_or_default();
            self.tcp.step(
                now,
                &mut FromIter([tcp::Command::Write { conn, bytes }].into_iter()),
            );
            did = true;
        }
        while let Some(output) = Source::<tls::Output<Bytes>>::next(&mut self.record) {
            did = true;
            if let tls::Output::Application {
                bytes,
                start,
                length,
            } = output
            {
                let plain = bytes[start..start + length].to_vec();
                self.record.step(
                    now,
                    &mut FromIter([tls::Command::Buffer(bytes)].into_iter()),
                );
                self.http.step(
                    now,
                    &mut FromIter([http1::Input::Bytes(Piece::new(plain))].into_iter()),
                );
            }
        }
        if let Some(piece) = self.replies.pop_front() {
            let mut command = FromIter([tls::Command::Application(piece)].into_iter());
            self.record.step(now, &mut command);
            match command.0.next() {
                Some(tls::Command::Application(left)) => self.replies.push_front(left),
                _ => did = true,
            }
        }
        did |= SM::<http1::Input<Bytes>>::step(
            &mut self.http,
            now,
            &mut FromIter(core::iter::empty()),
        )
        .is_some();
        while let Some(event) = Source::<http1::Event<Bytes, 1024>>::next(&mut self.http) {
            did = true;
            if matches!(event, http1::Event::End) && !self.served {
                self.served = true;
                let head =
                    std::format!("HTTP/1.1 200 OK\r\ncontent-length: {}\r\n\r\n", PAGE.len());
                for command in [
                    http1::Command::Head(Piece::new(head.into_bytes())),
                    http1::Command::Body(Piece::new(PAGE.to_vec())),
                    http1::Command::End,
                ] {
                    self.http.step(now, &mut FromIter([command].into_iter()));
                    while let Some(http1::Wire::Bytes(piece)) =
                        Source::<http1::Wire<Bytes>>::next(&mut self.http)
                    {
                        self.replies.push_back(piece);
                    }
                }
            }
        }
        did
    }
}

impl Fetcher {
    fn new(address: Ipv4Addr, site: Ipv4Addr, trust: &[u8]) -> Result<Self, &'static str> {
        let mut tcp = Tcp::new(address.into(), Seeds(200), limits()).ok_or("tcp")?;
        tcp.step(
            Time(0),
            &mut FromIter(
                [tcp::Command::Open {
                    local: Endpoint::new(address.into(), 40000),
                    remote: Endpoint::new(site.into(), 443),
                    settings: tcp::Settings::default(),
                }]
                .into_iter(),
            ),
        );
        Ok(Self {
            tcp,
            conn: None,
            credit: 0,
            tls: browser(trust)?,
            asked: false,
            page: Vec::new(),
        })
    }

    fn run(&mut self, now: Time) -> bool {
        let mut did = false;
        while let Some(event) = Source::<tcp::Event<Bytes>>::next(&mut self.tcp) {
            did = true;
            match event {
                tcp::Event::Established { conn, .. } => {
                    self.conn = Some(conn);
                    self.tcp.step(
                        now,
                        &mut FromIter(
                            [tcp::Command::Read {
                                conn,
                                more: 1 << 20,
                            }]
                            .into_iter(),
                        ),
                    );
                }
                tcp::Event::Writable { more, .. } => self.credit = self.credit.saturating_add(more),
                tcp::Event::Data { bytes, .. } => {
                    let mut reader = bytes.as_ref();
                    while !reader.is_empty() {
                        if self.tls.read_tls(&mut reader).is_err() {
                            break;
                        }
                        let _ = self.tls.process_new_packets();
                    }
                }
                _ => {}
            }
        }
        if !self.tls.is_handshaking() && !self.asked {
            self.asked = true;
            let _ = self
                .tls
                .writer()
                .write_all(b"GET / HTTP/1.1\r\nhost: site.test\r\n\r\n");
        }
        let mut plain = [0u8; 4096];
        while let Ok(n) = self.tls.reader().read(&mut plain) {
            if n == 0 {
                break;
            }
            self.page.extend_from_slice(&plain[..n]);
            did = true;
        }
        if let Some(conn) = self.conn
            && self.tls.wants_write()
            && self.credit > 0
        {
            let mut out = Vec::new();
            let _ = self.tls.write_tls(&mut out);
            if out.len() <= self.credit {
                self.credit -= out.len();
                self.tcp.step(
                    now,
                    &mut FromIter([tcp::Command::Write { conn, bytes: out }].into_iter()),
                );
                did = true;
            }
        }
        did
    }
}

/// The site's certificate (its signature is randomized, so both runs share
/// one) and its signing key.
type Credentials = (Bytes, <EcdsaP256Sha256 as Sign>::Private);

fn fetch(credentials: &Credentials) -> Result<(Bytes, Trace, Net<Segment<Bytes>>), &'static str> {
    let (fetcher_at, site_at) = (Ipv4Addr::new(10, 0, 0, 1), Ipv4Addr::new(10, 0, 0, 2));
    let mut net = Net::new();
    let a = net.attach(Link {
        delay: 5_000,
        holds: 64,
    });
    let b = net.attach(Link {
        delay: 7_000,
        holds: 64,
    });
    net.route(v4(1), a);
    net.route(v4(2), b);
    let mut site = Site::new(site_at, credentials)?;
    let mut fetcher = Fetcher::new(fetcher_at, site_at, &credentials.0)?;
    let mut trace = Trace::new();
    let mut now = Time(0);
    for _ in 0..10_000 {
        let mut busy = true;
        while busy {
            busy = false;
            busy |= fetcher.tcp.step(now, net.at(a)) == Some(now);
            busy |= site.tcp.step(now, net.at(b)) == Some(now);
            busy |= fetcher.run(now);
            busy |= site.run(now);
            let mut out = Tap {
                inner: &mut fetcher.tcp,
                trace: &mut trace,
                now,
                port: a,
            };
            busy |= net.at(a).step(now, &mut out) == Some(now);
            let mut out = Tap {
                inner: &mut site.tcp,
                trace: &mut trace,
                now,
                port: b,
            };
            busy |= net.at(b).step(now, &mut out) == Some(now);
        }
        if fetcher.page.ends_with(PAGE) {
            return Ok((fetcher.page, trace, net));
        }
        let idle = &mut FromIter(core::iter::empty());
        let wakes = [
            net.step(now, idle),
            SM::<tcp::Command<Bytes>>::step(
                &mut fetcher.tcp,
                now,
                &mut FromIter(core::iter::empty()),
            ),
            SM::<tcp::Command<Bytes>>::step(&mut site.tcp, now, &mut FromIter(core::iter::empty())),
        ];
        now = wakes
            .into_iter()
            .flatten()
            .filter(|t| t.0 > now.0)
            .min()
            .ok_or("nothing left to wait for")?;
    }
    Err("the page did not arrive")
}

#[test]
fn a_page_crosses_the_network_over_http1_on_tls_on_tcp_and_a_second_run_sends_the_same_packets()
-> Result<(), &'static str> {
    let credentials = credentials()?;
    let (page, first, net) = fetch(&credentials)?;
    assert!(page.starts_with(b"HTTP/1.1 200 OK"));
    assert!(page.ends_with(PAGE));
    let drops = net.drops();
    assert_eq!(drops, Drops::default(), "no packet was dropped");
    assert_eq!(net.taken(), net.delivered() + net.held() as u64);
    assert!(
        first.len() > 6,
        "the handshake and the page took several packets"
    );
    let (_, second, _) = fetch(&credentials)?;
    assert!(
        first == second,
        "the same world sends the same packets at the same times"
    );
    Ok(())
}
