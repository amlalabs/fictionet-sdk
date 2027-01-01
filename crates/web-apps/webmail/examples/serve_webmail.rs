//! Serves Postbox over Fictionet HTTP/1.1 (or HTTPS) and SMTP inside a
//! loopback-only network namespace.

use std::collections::VecDeque;
use std::error::Error;
use std::fs;
use std::io::{self, BufRead, ErrorKind, Read, Write};
use std::net::{Ipv4Addr, TcpListener, TcpStream as HostStream};
use std::num::NonZeroUsize;
use std::sync::Arc;
use std::sync::atomic::{AtomicI64, Ordering};
use std::thread;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use fictionet_core::byte_stream::octets::Octets;
use fictionet_core::{Address, Cidr, Time};
use fictionet_engine_smtp::{
    Command as SmtpCmd, Config as SmtpConfig, Event as SmtpEvent, Role, Smtp, Transfer,
};
use fictionet_interface_byte_stream::{Command as Down, Event as Up, ReceiveEnd};
use fictionet_net::address::HardwareAddress;
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet, Secrets, TcpStream};
use fictionet_web::{Https, Limits, Server, Turn, Visit};
use fictionet_web_app_webmail::Webmail;
use rustls::ServerConfig;
use rustls::pki_types::PrivatePkcs8KeyDer;
use rustls::server::ResolvesServerCertUsingSni;
use rustls::sign::CertifiedKey;

#[path = "../../../web/tests/support/relay.rs"]
mod relay;

const ADDRESS: Address = Address::V4([10, 7, 0, 2]);
const BACKLOG: usize = 32;
const BUFFERS: TcpBuffers = TcpBuffers::new().receive_bytes(32768).send_bytes(32768);

fn require_loopback_only() -> io::Result<()> {
    let devices = fs::read_to_string("/proc/net/dev")?;
    let interfaces = devices.lines().filter_map(|line| line.split_once(':'));
    if !interfaces.map(|(name, _)| name.trim()).eq(["lo"]) {
        return Err(io::Error::other("run under unshare -Urn with only lo up"));
    }
    Ok(())
}

fn random() -> io::Result<[u8; 32]> {
    let mut bytes = [0; 32];
    fs::File::open("/dev/urandom")?.read_exact(&mut bytes)?;
    Ok(bytes)
}

fn tls_config() -> Result<ServerConfig, Box<dyn Error>> {
    let server = ServerConfig::builder();
    let mut keys = ResolvesServerCertUsingSni::new();
    let rcgen::CertifiedKey { cert, signing_key } =
        rcgen::generate_simple_self_signed(vec!["mail.test".into()])?;
    let key = PrivatePkcs8KeyDer::from(signing_key.serialize_der());
    let pair = CertifiedKey::from_der(
        vec![cert.der().clone()],
        key.into(),
        server.crypto_provider(),
    )?;
    keys.add("mail.test", pair)?;
    Ok(server
        .with_no_client_auth()
        .with_cert_resolver(Arc::new(keys)))
}

struct SmtpPeer {
    host: HostStream,
    engine: Smtp,
    out: VecDeque<u8>,
    pending: Option<SmtpCmd>,
    closing: bool,
}

impl SmtpPeer {
    fn new(host: HostStream, now: Time) -> Result<Self, Box<dyn Error>> {
        host.set_nonblocking(true)?;
        let config = SmtpConfig {
            name: "mail.test".into(),
            ..SmtpConfig::default()
        };
        let engine = Smtp::new(now, Role::Server, config)?;
        Ok(Self {
            host,
            engine,
            out: VecDeque::new(),
            pending: None,
            closing: false,
        })
    }

    fn drive(&mut self, now: Time, site: &mut Webmail) -> bool {
        let mut active = false;
        let _ = self.engine.step(now);

        if self.engine.room_below() {
            let mut buf = [0u8; 4096];
            match self.host.read(&mut buf) {
                Ok(0) => {
                    let _ = self.engine.take_below(now, Up::Ended(ReceiveEnd::Normal));
                    return false;
                }
                Ok(n) => {
                    let _ = self.engine.take_below(
                        now,
                        Up::Data {
                            span: Octets::new(buf[..n].to_vec()),
                        },
                    );
                    active = true;
                }
                Err(e) if e.kind() == ErrorKind::WouldBlock => {}
                Err(_) => return false,
            }
        }

        if let Some(cmd) = self.pending.take() {
            if self.engine.take_above(now, cmd.clone()).is_err() {
                self.pending = Some(cmd);
            } else {
                active = true;
            }
        }

        while self.pending.is_none() {
            let Some(event) = self.engine.give_above() else {
                break;
            };
            active = true;
            if let Some(answer) = site.smtp(event)
                && self.engine.take_above(now, answer.clone()).is_err()
            {
                self.pending = Some(answer);
            }
        }

        while let Some(cmd) = self.engine.give_below() {
            active = true;
            match cmd {
                Down::Write { span } => self.out.extend(span.bytes()),
                Down::FinishWrite | Down::Close | Down::Abort => self.closing = true,
            }
        }

        while !self.out.is_empty() {
            let (front, _) = self.out.as_slices();
            match self.host.write(front) {
                Ok(0) => return false,
                Ok(n) => {
                    self.out.drain(..n);
                    active = true;
                }
                Err(e) if e.kind() == ErrorKind::WouldBlock => break,
                Err(_) => return false,
            }
        }

        !(self.closing && self.out.is_empty()) || active
    }
}

fn deliver_local_outbox(site: &mut Webmail, now: Time) {
    while let Some(message) = site.give_mail() {
        let mut client = Smtp::new(
            now,
            Role::Client,
            SmtpConfig {
                name: "mail.test".into(),
                ..SmtpConfig::default()
            },
        )
        .unwrap();
        let mut server = Smtp::new(
            now,
            Role::Server,
            SmtpConfig {
                name: "mail.test".into(),
                ..SmtpConfig::default()
            },
        )
        .unwrap();
        let mut send = Some(SmtpCmd::Send(Box::new(message), Transfer::Data));
        let mut c2s = VecDeque::new();
        let mut s2c = VecDeque::new();
        for _ in 0..100_000 {
            let mut progress = client.step(now);
            progress |= server.step(now);
            if let Some(event) = client.give_above() {
                progress = true;
                match event {
                    SmtpEvent::Ready(_) => {
                        if let Some(cmd) = send.take() {
                            let _ = client.take_above(now, cmd);
                        }
                    }
                    SmtpEvent::Results(_) => break,
                    _ => {}
                }
            }
            if let Some(event) = server.give_above() {
                progress = true;
                if let Some(answer) = site.smtp(event) {
                    let _ = server.take_above(now, answer);
                }
            }
            if let Some(Down::Write { span }) = client.give_below() {
                c2s.push_back(Up::Data { span });
                progress = true;
            }
            if server.room_below()
                && let Some(input) = c2s.pop_front()
            {
                let _ = server.take_below(now, input);
                progress = true;
            }
            if let Some(Down::Write { span }) = server.give_below() {
                s2c.push_back(Up::Data { span });
                progress = true;
            }
            if client.room_below()
                && let Some(input) = s2c.pop_front()
            {
                let _ = client.take_below(now, input);
                progress = true;
            }
            if !progress {
                break;
            }
        }
    }
}

enum WebServer {
    Http(Box<Server<Webmail>>),
    Https(Box<Server<Webmail, Https>>),
}

impl WebServer {
    fn drive<'a>(
        &'a mut self,
        now: Time,
        net: &mut OwnedNet,
        site: &Webmail,
        budget: NonZeroUsize,
    ) -> Result<Turn<'a, Webmail>, fictionet_web::Error> {
        match self {
            Self::Http(s) => s.drive(now, net, site, budget),
            Self::Https(s) => s.drive(now, net, site, budget),
        }
    }
}

fn spawn_clock_reader() -> Arc<AtomicI64> {
    let clock_offset = Arc::new(AtomicI64::new(0));
    let offset_reader = Arc::clone(&clock_offset);
    thread::spawn(move || {
        let stdin = io::stdin();
        for line in stdin.lock().lines().map_while(Result::ok) {
            if let Some(secs) = line.trim().strip_prefix("advance ")
                && let Ok(delta) = secs.trim().parse::<i64>()
            {
                offset_reader.fetch_add(delta, Ordering::Relaxed);
                let _ = writeln!(io::stdout(), "advanced {delta}");
                let _ = io::stdout().flush();
            }
        }
    });
    clock_offset
}

fn main() -> Result<(), Box<dyn Error>> {
    require_loopback_only()?;

    let mut args = std::env::args().skip(1);
    let http_port: u16 = args
        .next()
        .ok_or("usage: serve <http-port> <smtp-port> [--https]")?
        .parse()?;
    let smtp_port: u16 = args
        .next()
        .ok_or("usage: serve <http-port> <smtp-port> [--https]")?
        .parse()?;
    let https = args.next().as_deref() == Some("--https");

    let mut site = Webmail::default();
    site.add_account("alice@mail.test", "tulip-garden").unwrap();
    site.add_account("bob@mail.test", "cedar-bridge").unwrap();
    site.add_account("carol@mail.test", "amber-lantern")
        .unwrap();
    let clock_offset = spawn_clock_reader();

    let mut device = Loopback::new(Medium::Ip);
    let secrets = Secrets {
        tcp_sequence_numbers: random()?,
        tcp_ports: random()?,
        udp_ports: random()?,
        ipv4_identifications: random()?,
        neighbor_times: random()?,
        duplicate_address_nonces: random()?,
    };
    let mut net = Net::builder(HardwareAddress::Ip, secrets)
        .tcp_capacity(64)
        .build(&mut device, Instant::ZERO)?;
    net.set_ip_addrs(&[Cidr::new(ADDRESS, 24)?])?;
    let listener = net.listen(http_port, BACKLOG, BUFFERS, TcpOptions::new())?;
    let epoch = i64::try_from(SystemTime::now().duration_since(UNIX_EPOCH)?.as_secs())?;
    let limits = Limits {
        connections: NonZeroUsize::new(32).unwrap(),
        unix_epoch: Some(epoch),
        ..Limits::default()
    };
    let server = if https {
        WebServer::Https(Box::new(Server::https(listener, tls_config()?, limits)))
    } else {
        WebServer::Http(Box::new(Server::http1(listener, limits)))
    };

    let http_host = TcpListener::bind((Ipv4Addr::LOCALHOST, http_port))?;
    http_host.set_nonblocking(true)?;
    let smtp_host = TcpListener::bind((Ipv4Addr::LOCALHOST, smtp_port))?;
    smtp_host.set_nonblocking(true)?;

    let scheme = if https { "https" } else { "http" };
    println!("{scheme}://mail.test:{http_port}/ smtp=127.0.0.1:{smtp_port}");
    io::stdout().flush()?;

    let mut runner = Runner {
        site,
        net,
        device,
        server,
        http_host,
        smtp_host,
        http_port,
        epoch,
        clock_offset,
    };
    runner.run()
}

struct Runner {
    site: Webmail,
    net: OwnedNet,
    device: Loopback,
    server: WebServer,
    http_host: TcpListener,
    smtp_host: TcpListener,
    http_port: u16,
    epoch: i64,
    clock_offset: Arc<AtomicI64>,
}

impl Runner {
    fn run(&mut self) -> Result<(), Box<dyn Error>> {
        let mut http_pairs: Vec<(HostStream, TcpStream)> = Vec::new();
        let mut smtp_peers: Vec<SmtpPeer> = Vec::new();
        let budget = NonZeroUsize::new(128).unwrap();
        let start = std::time::Instant::now();

        loop {
            let elapsed = start.elapsed();
            let at = Instant::from_micros(i64::try_from(elapsed.as_micros())?);
            let now = Time(u64::try_from(elapsed.as_micros())?);

            self.accept(&mut http_pairs, &mut smtp_peers, now)?;
            for i in (0..http_pairs.len()).rev() {
                let (host, peer) = &mut http_pairs[i];
                if !relay::relay(host, &mut self.net, peer)? {
                    drop(http_pairs.swap_remove(i));
                }
            }
            for i in (0..smtp_peers.len()).rev() {
                if !smtp_peers[i].drive(now, &mut self.site) {
                    drop(smtp_peers.swap_remove(i));
                }
            }
            deliver_local_outbox(&mut self.site, now);

            self.net.poll(at, &mut self.device);
            match self.server.drive(now, &mut self.net, &self.site, budget) {
                Ok(Turn::Request(call)) => {
                    let offset = self.clock_offset.load(Ordering::Relaxed);
                    let visit = Visit {
                        unix_seconds: self
                            .epoch
                            .saturating_add(i64::try_from(elapsed.as_secs())?)
                            .saturating_add(offset),
                        random: random()?,
                        user: None,
                    };
                    call.answer(&mut self.site, visit);
                    deliver_local_outbox(&mut self.site, now);
                }
                Ok(Turn::More) => {}
                Ok(Turn::Idle) => {
                    self.net.poll_egress(at, &mut self.device);
                    thread::sleep(Duration::from_millis(1));
                }
                Err(error @ fictionet_web::Error::Transport) => return Err(error.into()),
                Err(error) => eprintln!("connection closed after {error}"),
            }
        }
    }

    fn accept(
        &mut self,
        http_pairs: &mut Vec<(HostStream, TcpStream)>,
        smtp_peers: &mut Vec<SmtpPeer>,
        now: Time,
    ) -> Result<(), Box<dyn Error>> {
        if http_pairs.len() < BACKLOG {
            match self.http_host.accept() {
                Ok((host, _)) => {
                    host.set_nonblocking(true)?;
                    if let Ok(peer) = self.net.connect(
                        (ADDRESS, self.http_port),
                        LocalPort::Any,
                        BUFFERS,
                        TcpOptions::new(),
                    ) {
                        http_pairs.push((host, peer));
                    }
                }
                Err(e) if e.kind() == ErrorKind::WouldBlock => {}
                Err(e) => return Err(e.into()),
            }
        }
        if smtp_peers.len() < BACKLOG {
            match self.smtp_host.accept() {
                Ok((host, _)) => {
                    if let Ok(peer) = SmtpPeer::new(host, now) {
                        smtp_peers.push(peer);
                    }
                }
                Err(e) if e.kind() == ErrorKind::WouldBlock => {}
                Err(e) => return Err(e.into()),
            }
        }
        Ok(())
    }
}
