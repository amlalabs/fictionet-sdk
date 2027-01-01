//! Public calls over the real TCP stack. Neither endpoint stores the representation.
use fictionet_core::{Address, Cidr, Time};
use fictionet_net::{
    Net, OwnedNet, Secrets,
    address::HardwareAddress,
    phy::{Loopback, Medium},
    socket::{
        LocalPort,
        tcp::{TcpBuffers, TcpOptions},
    },
    time::Instant,
};
use fictionet_web::{
    Body, Bytes, Client, Field, Limits, Origin, Outgoing, Reply, Request, Response, Scheme, Server,
    Shared, Site, Turn, Visit,
};
use std::num::NonZeroUsize;

const HOST: &str = "files.test";
const ADDRESS: Address = Address::V4([10, 0, 0, 1]);

/// A generated file. Each piece depends on the offset of the previous one.
#[derive(Clone, Debug)]
struct File {
    sent: usize,
    len: usize,
    chunked: bool,
}
impl File {
    const fn new(len: usize, chunked: bool) -> Self {
        Self {
            sent: 0,
            len,
            chunked,
        }
    }
}
impl Body for File {
    fn remaining(&self) -> Option<u64> {
        (!self.chunked).then_some((self.len - self.sent) as u64)
    }
    fn next(&mut self, limit: NonZeroUsize) -> Option<Bytes> {
        let n = (self.len - self.sent).min(limit.get());
        if n == 0 {
            return None;
        }
        let data = (self.sent..self.sent + n)
            .map(|i| i as u8)
            .collect::<Vec<_>>();
        self.sent += n;
        Some(Bytes::new(Shared::from(data)))
    }
}

fn check(at: usize, data: &[u8]) {
    assert!(data.iter().enumerate().all(|(i, &b)| b == (i + at) as u8));
}

#[derive(Clone, Default)]
struct Files {
    credit: usize,
    uploads: Vec<usize>,
    size: usize,
}

impl Site for Files {
    type Upload = usize;
    type Body = File;
    fn begin(&self, head: Request<'_>) -> Result<usize, Reply<File>> {
        assert_eq!(head.origin.host, HOST);
        assert_eq!(head.peer.address, ADDRESS);
        assert_ne!(head.peer.port, 0);
        if head.path_and_query == "/deny" {
            return Err(Reply {
                status: 413,
                fields: Vec::new(),
                body: File::new(0, false),
            });
        }
        Ok(0)
    }
    fn receive(&self, n: &mut usize, data: &[u8]) -> Result<usize, Reply<File>> {
        let count = self.credit.min(data.len());
        check(*n, &data[..count]);
        *n += count;
        Ok(count)
    }
    fn finish(&mut self, head: Request<'_>, n: usize, _: &[Field], _: Visit<'_>) -> Reply<File> {
        if let Some(length) = head.length {
            assert_eq!(length, n as u64);
        }
        self.uploads.push(n);
        Reply {
            status: 200,
            fields: vec![("x-path".into(), head.path_and_query.as_bytes().to_vec())],
            body: File::new(self.size, true),
        }
    }
}

#[derive(Clone)]
struct Run {
    net: OwnedNet,
    device: Loopback,
    site: Files,
    server: Server<Files>,
    client: Client<File>,
    ms: i64,
    received: usize,
    status: Option<u16>,
    interim: usize,
    complete: bool,
}

impl Run {
    fn new(buffer: usize) -> Self {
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
        net.set_ip_addrs(&[Cidr::new(ADDRESS, 24).unwrap()])
            .unwrap();
        let buffers = TcpBuffers::new().send_bytes(buffer).receive_bytes(buffer);
        let listener = net.listen(80, 1, buffers, TcpOptions::new()).unwrap();
        let stream = net
            .connect((ADDRESS, 80), LocalPort::Any, buffers, TcpOptions::new())
            .unwrap();
        let limits = Limits {
            connections: NonZeroUsize::MIN,
            unix_epoch: Some(1_700_000_000),
            ..Limits::default()
        };
        let server = Server::http1(listener, limits);
        let origin = Origin {
            scheme: Scheme::Http,
            host: HOST,
            port: 80,
        };
        let client = Client::http1(Time(0), stream, origin, limits).unwrap();
        Self {
            net,
            device,
            site: Files {
                credit: usize::MAX,
                ..Files::default()
            },
            server,
            client,
            ms: 0,
            received: 0,
            status: None,
            interim: 0,
            complete: false,
        }
    }

    fn start(&mut self, path: &str, upload: usize, chunked: bool, expect: bool, download: usize) {
        self.site.size = download;
        self.received = 0;
        self.status = None;
        self.complete = false;
        let mut fields = Vec::new();
        if expect {
            fields.push(("Expect".into(), b"100-continue".to_vec()));
        }
        let req = Outgoing {
            method: if upload > 0 { "POST" } else { "GET" }.into(),
            path_and_query: path.into(),
            fields,
            body: File::new(upload, chunked),
        };
        self.client
            .take_above(Time(self.ms as u64 * 1000), req)
            .unwrap();
    }

    fn step(&mut self) {
        self.ms += 1;
        let now = Time(self.ms as u64 * 1000);
        self.net
            .poll(Instant::from_millis(self.ms), &mut self.device);
        let budget = NonZeroUsize::new(32).unwrap();
        self.client.drive(now, &mut self.net, budget).unwrap();
        if let Some(event) = self.client.give_above() {
            match event {
                Response::Interim { status, .. } => {
                    assert_eq!(status, 100);
                    self.interim += 1;
                }
                Response::Head { status, fields, .. } => {
                    self.status = Some(status);
                    assert!(
                        fields
                            .iter()
                            .any(|(k, v)| k.eq_ignore_ascii_case("date") && v.len() == 29)
                    );
                }
                Response::Content { bytes, .. } => {
                    check(self.received, bytes.bytes());
                    self.received += bytes.len();
                }
                Response::End { .. } => self.complete = true,
                Response::Failed { reason, .. } => panic!(
                    "failed at {} after {} bytes: {reason:?}, {:?} {:?} {:?} {:?}",
                    self.ms,
                    self.received,
                    self.site.uploads,
                    self.status,
                    self.client.wake(),
                    self.server.wake()
                ),
            }
        }
        if let Turn::Request(call) = self
            .server
            .drive(now, &mut self.net, &self.site, budget)
            .unwrap()
        {
            call.answer(
                &mut self.site,
                Visit {
                    unix_seconds: 1_700_000_000,
                    random: [7; 32],
                    user: None,
                },
            );
        }
    }

    fn until(&mut self, done: impl Fn(&Self) -> bool) {
        for _ in 0..500_000 {
            if done(self) {
                return;
            }
            self.step();
        }
        panic!(
            "stalled after {:?} uploads, status {:?}, {} received",
            self.site.uploads, self.status, self.received
        )
    }

    fn finish(&mut self) {
        self.until(|r| r.complete);
        assert_eq!(self.status, Some(200));
        assert_eq!(self.received, self.site.size);
    }
}

#[test]
fn partial_writes_and_forks_in_both_directions() {
    let mut run = Run::new(1024);
    run.start("/a", 100_031, true, true, 71_339);
    run.site.credit = 0;
    for _ in 0..120 {
        run.step();
    }
    assert_eq!(run.interim, 1);
    assert_eq!(run.site.uploads, []);
    run.site.credit = 127;
    for _ in 0..6 {
        run.step();
    }
    assert_eq!(run.site.uploads, []);
    let mut a = run.clone();
    a.finish();
    run.until(|r| r.received > 0);
    assert!(run.received < run.site.size);
    let mut b = run.clone();
    run.finish();
    b.finish();
    for r in [&mut run, &mut a, &mut b] {
        assert_eq!(r.site.uploads, [100_031]);
        r.start("/b", 0, false, false, 909);
        r.finish();
        assert_eq!(r.site.uploads, [100_031, 0]);
    }
    run.start("/c", 73, false, false, 0);
    run.finish();
    assert_eq!(b.site.uploads, [100_031, 0]);
}

#[test]
fn refusal_at_the_head_never_commits() {
    let mut run = Run::new(2048);
    run.start("/deny", 100_000, false, true, 0);
    run.until(|r| r.complete);
    assert_eq!(run.status, Some(413));
    assert_eq!(run.site.uploads, []);
}

#[test]
fn large_upload() {
    let mut run = Run::new(32768);
    run.start("/upload", 100_000_000, false, false, 0);
    run.finish();
    assert_eq!(run.site.uploads, [100_000_000]);
}

#[test]
fn large_download() {
    let mut run = Run::new(32768);
    run.start("/download", 0, false, false, 100_000_000);
    run.finish();
}
