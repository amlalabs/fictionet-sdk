//! One sandbox floods `web::Sites` with everything at once: made-up DNS
//! names, names under a wildcard site, unfinished fragments, SYNs it never
//! completes, and HTTP connections it holds open. The world's memory must
//! stay bounded, the limits must hold, and another sandbox must still be
//! served.
//!
//! Each test runs in a process of its own, because it measures the
//! process's memory.

use fictionet_test_support::timeout;

use fictionet_test_support::sandbox::Machine;
use fictionet_test_support::sandbox::machine;

use std::convert::Infallible;
use std::net::{Ipv4Addr, SocketAddr};
use std::task::{Context, Poll};
use std::time::Duration;

use bytes::Bytes;
use fictionet::prelude::*;
use fictionet::stdlib::protocols::dns::op::{Message, Query};
use fictionet::stdlib::protocols::dns::rr::{Name, RData, RecordType};
use fictionet::stdlib::{network::ip, web};
use fictionet::{Cx, End, Packet, block_on, lab, run};
use http::{Request, Response};
use http_body_util::Full;

const GATEWAY: Ipv4Addr = Ipv4Addr::new(10, 0, 0, 1);
const ME: Ipv4Addr = Ipv4Addr::new(10, 0, 0, 2);
const OTHER: Ipv4Addr = Ipv4Addr::new(10, 0, 0, 3);
const SYN: u8 = 0x02;
const ACK: u8 = 0x10;

#[derive(Clone)]
struct Hello;

impl tower_service::Service<Request<fictionet_extras::httpd::HttpBody>> for Hello {
    type Response = Response<Full<Bytes>>;
    type Error = Infallible;
    type Future = std::future::Ready<Result<Self::Response, Infallible>>;

    fn poll_ready(&mut self, _: &mut Context<'_>) -> Poll<Result<(), Infallible>> {
        Poll::Ready(Ok(()))
    }

    fn call(&mut self, _: Request<fictionet_extras::httpd::HttpBody>) -> Self::Future {
        std::future::ready(Ok(Response::new(Full::new(Bytes::from_static(b"hello\n")))))
    }
}

/// The process's resident memory, in bytes.
fn rss() -> usize {
    let statm = std::fs::read_to_string("/proc/self/statm").unwrap();
    let pages: usize = statm.split_whitespace().nth(1).unwrap().parse().unwrap();
    pages * 4096
}

fn mib(n: usize) -> f64 {
    n as f64 / (1 << 20) as f64
}

/// An IPv4 packet; `frag` is the flags and offset field.
fn ipv4(src: Ipv4Addr, dst: Ipv4Addr, proto: u8, id: u16, frag: u16, payload: &[u8]) -> Packet {
    let mut p = vec![0x45, 0];
    p.extend_from_slice(&((20 + payload.len()) as u16).to_be_bytes());
    p.extend_from_slice(&id.to_be_bytes());
    p.extend_from_slice(&frag.to_be_bytes());
    p.extend_from_slice(&[64, proto, 0, 0]);
    p.extend_from_slice(&src.octets());
    p.extend_from_slice(&dst.octets());
    ip::set_header_checksum(&mut p);
    p.extend_from_slice(payload);
    Packet::new(p)
}

fn udp(src: Ipv4Addr, sport: u16, dst: Ipv4Addr, dport: u16, data: &[u8]) -> Packet {
    let mut u = Vec::new();
    u.extend_from_slice(&sport.to_be_bytes());
    u.extend_from_slice(&dport.to_be_bytes());
    u.extend_from_slice(&((8 + data.len()) as u16).to_be_bytes());
    u.extend_from_slice(&[0, 0]);
    u.extend_from_slice(data);
    let sum = ip::transport_checksum(src.into(), dst.into(), 17, &u);
    u[6..8].copy_from_slice(&sum.to_be_bytes());
    ipv4(src, dst, 17, 0, 0x4000, &u)
}

#[allow(clippy::too_many_arguments)]
fn tcp_seg(
    src: Ipv4Addr,
    sport: u16,
    dst: Ipv4Addr,
    dport: u16,
    seq: u32,
    ack: u32,
    flags: u8,
    data: &[u8],
) -> Packet {
    let mut t = Vec::new();
    t.extend_from_slice(&sport.to_be_bytes());
    t.extend_from_slice(&dport.to_be_bytes());
    t.extend_from_slice(&seq.to_be_bytes());
    t.extend_from_slice(&ack.to_be_bytes());
    t.extend_from_slice(&[5 << 4, flags, 0xff, 0xff, 0, 0, 0, 0]);
    t.extend_from_slice(data);
    let sum = ip::transport_checksum(src.into(), dst.into(), 6, &t);
    t[16..18].copy_from_slice(&sum.to_be_bytes());
    ipv4(src, dst, 6, 0, 0x4000, &t)
}

fn query(name: &str, id: u16) -> Vec<u8> {
    let mut q = Message::query();
    q.metadata.id = id;
    q.add_query(Query::query(Name::from_ascii(name).unwrap(), RecordType::A));
    q.to_vec().unwrap()
}

/// Every packet that arrives on `raw` until it stays quiet for `quiet`.
async fn drain(fcx: &Cx, raw: &mut End, quiet: Duration) -> Vec<Packet> {
    let mut got = Vec::new();
    while let Some(Ok(p)) = timeout(fcx, quiet, fcx.recv(raw)).await {
        got.push(p);
    }
    got
}

/// The TCP header of a packet from the world, if it carries TCP.
fn tcp_of(p: &Packet) -> Option<&[u8]> {
    let ihl = (p[0] & 15) as usize * 4;
    (p[9] == 6).then(|| &p[ihl..])
}

async fn lookup(machine: &Machine, fcx: &Cx, name: &str) -> Ipv4Addr {
    let reply = machine
        .lookup(fcx, GATEWAY.into(), name, RecordType::A)
        .await
        .unwrap();
    reply
        .answers
        .iter()
        .find_map(|r| match &r.data {
            RData::A(a) => Some(a.0),
            _ => None,
        })
        .unwrap()
}

/// One HTTP/1.0 request for `host` at `to`. How long it took.
async fn get(machine: &Machine, fcx: &Cx, to: Ipv4Addr, host: &str) -> Duration {
    let started = fcx.now();
    let mut conn = fcx.run(machine
        .tcp
        .connect(fcx, SocketAddr::new(to.into(), 80)))
        .await
        .expect("the other sandbox connects");
    fcx.until_cancelled(
        conn.write_all(format!("GET / HTTP/1.0\r\nHost: {host}\r\n\r\n").as_bytes()),
    )
    .await
    .unwrap();
    let mut got = Vec::new();
    let mut buf = [0u8; 4096];
    loop {
        match fcx.until_cancelled(conn.read(&mut buf)).await.unwrap() {
            0 => break,
            n => got.extend_from_slice(&buf[..n]),
        }
    }
    let text = String::from_utf8_lossy(&got);
    assert!(
        text.starts_with("HTTP/1.0 200") && text.ends_with("hello\n"),
        "{text}"
    );
    let now = fcx.now();
    now.since_start() - started.since_start()
}

/// One test at a time.
static SERIAL: std::sync::Mutex<()> = std::sync::Mutex::new(());

#[test]
fn one_sandbox_flooding_everything_stays_bounded_and_others_are_served() {
    if crate::common::ran_in_own_process(
        "flood::one_sandbox_flooding_everything_stays_bounded_and_others_are_served",
    ) {
        return;
    }
    let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let result = block_on(lab(fictionet::Seed::from_u64(1), |fcx| async move {
            let sites =
                web::Sites::new(fictionet_extras::network::cdn_pools(), |host| match host {
                    "plain.test" => Some(web::SiteConfig::handler(fictionet_extras::httpd::tower(
                        Hello,
                    ))),
                    h if h.ends_with(".wild.test") => Some(web::SiteConfig::handler(
                        fictionet_extras::httpd::tower(Hello),
                    )),
                    _ => None,
                })
                .max_sites(1_000);
            let (attacher, attachments) = fictionet::attachments();
            sites.start(&fcx, attachments)?;
            let mut raw = attacher.attach("agent").unwrap();
            let other = machine(&fcx, attacher.attach("other").unwrap(), OTHER);
            let plain = lookup(&other, &fcx, "plain.test").await;
            let wild = lookup(&other, &fcx, "first.wild.test").await;
            get(&other, &fcx, plain, "plain.test").await;
            // The agent binds its address with its first packet.
            raw.send(udp(ME, 5353, GATEWAY, 53, &query("plain.test", 1)));
            drain(&fcx, &mut raw, Duration::from_millis(200)).await;
            let start = rss();
            let mut report = Vec::new();

            // 1. Names: 150,000 made up, none of which is kept; 1,000 under
            //    the wildcard, each of which gets a site.
            for i in 0..151_000u32 {
                let name = if i < 150_000 {
                    format!("n{i}.made-up.test")
                } else {
                    format!("w{i}.wild.test")
                };
                raw.send(udp(ME, 5353, GATEWAY, 53, &query(&name, i as u16)));
                if i % 256 == 255 {
                    drain(&fcx, &mut raw, Duration::from_millis(1)).await;
                }
            }
            drain(&fcx, &mut raw, Duration::from_millis(300)).await;
            report.push(("names", rss()));
            get(&other, &fcx, plain, "plain.test").await;

            // 2. Fragments: 20,000 first halves of 1,400 bytes that never
            //    finish, 27 MiB in all, past the 4 MiB that may wait.
            let data = [0xab; 1400];
            for id in 0..20_000u16 {
                raw.send(ipv4(ME, plain, 17, id, 0x2000, &data));
                if id % 256 == 255 {
                    drain(&fcx, &mut raw, Duration::from_millis(1)).await;
                }
            }
            drain(&fcx, &mut raw, Duration::from_millis(200)).await;
            report.push(("fragments", rss()));
            get(&other, &fcx, plain, "plain.test").await;

            // 3. SYNs: 20,000 that are never completed, to one machine.
            //    Every SYN-ACK is counted, from every drain.
            let mut synacks = std::collections::BTreeSet::new();
            let mut count = |got: Vec<Packet>| {
                for p in got {
                    if let Some(t) = tcp_of(&p)
                        && p[12..16] == wild.octets()
                        && t[13] & (SYN | ACK) == SYN | ACK
                    {
                        synacks.insert(u16::from_be_bytes([t[2], t[3]]));
                    }
                }
            };
            for port in 0..20_000u16 {
                raw.send(tcp_seg(ME, 20_000 + port, wild, 80, 1000, 0, SYN, &[]));
                if port % 256 == 255 {
                    count(drain(&fcx, &mut raw, Duration::from_millis(1)).await);
                }
            }
            count(drain(&fcx, &mut raw, Duration::from_millis(300)).await);
            report.push(("SYNs", rss()));
            // One address has its share of the backlog: 256 waiting.
            assert!(
                !synacks.is_empty() && synacks.len() <= 256,
                "{} SYN-ACKs",
                synacks.len()
            );
            get(&other, &fcx, wild, "first.wild.test").await;

            // 4. HTTP connections: 1,000 complete handshakes and requests,
            //    held open. The machine serves 256 and resets the rest. A
            //    SYN past the sandbox's share of the backlog gets no answer,
            //    so it is sent again, as a client would.
            let request = b"GET / HTTP/1.1\r\nHost: plain.test\r\n\r\n";
            let mut answered = std::collections::BTreeSet::new();
            let mut served = std::collections::BTreeSet::new();
            let mut reset = std::collections::BTreeSet::new();
            for _round in 0..50 {
                let mut sent = 0;
                for port in 50_000..51_000u16 {
                    if !answered.contains(&port) {
                        raw.send(tcp_seg(ME, port, plain, 80, 1000, 0, SYN, &[]));
                        sent += 1;
                    }
                }
                if sent == 0 {
                    break;
                }
                let mut pending = drain(&fcx, &mut raw, Duration::from_millis(300)).await;
                while !pending.is_empty() {
                    for p in std::mem::take(&mut pending) {
                        // Only this flood's answers: SYN-ACKs from the SYN
                        // flood's machine may still come.
                        let Some(t) = tcp_of(&p) else { continue };
                        let port = u16::from_be_bytes([t[2], t[3]]);
                        if p[12..16] != plain.octets() || !(50_000..51_000).contains(&port) {
                            continue;
                        }
                        let seq = u32::from_be_bytes([t[4], t[5], t[6], t[7]]);
                        let off = (t[12] >> 4) as usize * 4;
                        if t[13] & (SYN | ACK) == SYN | ACK {
                            if answered.insert(port) {
                                raw.send(tcp_seg(
                                    ME,
                                    port,
                                    plain,
                                    80,
                                    1001,
                                    seq.wrapping_add(1),
                                    ACK,
                                    request,
                                ));
                            }
                        } else if t[13] & 0x04 != 0 {
                            reset.insert(port);
                        } else if t.len() > off {
                            served.insert(port);
                        }
                    }
                    pending = drain(&fcx, &mut raw, Duration::from_millis(300)).await;
                }
            }
            report.push(("connections", rss()));
            assert_eq!(served.len(), 256, "connections served");
            assert_eq!(reset.len(), 1000 - 256, "connections reset");
            get(&other, &fcx, plain, "plain.test").await;

            let mut last = start;
            for (what, at) in &report {
                eprintln!("{what}: +{:.1} MiB", mib(at.saturating_sub(last)));
                last = *at;
            }
            let grew = last.saturating_sub(start);
            eprintln!("in all: +{:.1} MiB", mib(grew));
            // The names turned down are not kept. The 1,000 sites each have
            // two machines (IPv4 and IPv6) of about 11 KiB, so about 22 MiB.
            // Fragments and sockets are capped. Measured: names +25 MiB,
            // fragments +6 MiB, connections +140 MiB.
            assert!(grew < 200 << 20, "the world grew by {:.1} MiB", mib(grew));
            Err::<(), fictionet::Error>(fictionet::Error::msg("done"))
        }));
        let _ = tx.send(result.map_err(|e| e.to_string()));
    });
    let result = rx
        .recv_timeout(Duration::from_secs(180))
        .expect("timed out");
    assert_eq!(result, Err("done".to_owned()));
}

/// Several sandboxes attached through real sockets, each sending packets
/// as fast as its socket takes them, send faster than the router forwards.
/// The links between them drop what does not fit, so the world's memory
/// stays bounded, and another sandbox is still served. Found while writing
/// the first test: without the cap, four such sandboxes grew the world by
/// about 240 MiB a second.
#[test]
fn sandboxes_sending_as_fast_as_they_can_do_not_grow_the_world() {
    use fictionet::relay::{self, Hello, Message, unix};
    use std::io;
    use std::os::fd::AsRawFd;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, Ordering};

    if crate::common::ran_in_own_process(
        "flood::sandboxes_sending_as_fast_as_they_can_do_not_grow_the_world",
    ) {
        return;
    }
    let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let path = format!(
        "{}/fictionet-test-{}-flood.sock",
        std::env::temp_dir().display(),
        std::process::id()
    );
    let (attacher, attachments) = fictionet::attachments();
    let _listening = fictionet::listen(
        fictionet::WorldSocket::UnixSocket(path.clone().into()),
        attacher.clone(),
    )
    .unwrap();
    let stop = Arc::new(AtomicBool::new(false));
    let (sent, mut world_sent) = tokio::sync::watch::channel(0u64);
    let (attached, mut world_attached) = tokio::sync::watch::channel(0u64);
    let (tx, rx) = std::sync::mpsc::channel();
    let (senders_tx, senders_rx) = std::sync::mpsc::channel();
    let world_stop = stop.clone();
    let world_path = path.clone();
    std::thread::spawn(move || {
        let result = block_on(run(fictionet::Seed::random(), move |fcx| async move {
            let sites = web::Sites::new(fictionet_extras::network::cdn_pools(), |host| {
                (host == "plain.test")
                    .then(|| web::SiteConfig::handler(fictionet_extras::httpd::tower(Hello)))
            });
            // What the flood delivers: each sender's packets that reach the
            // gateway, which refuses them at its closed port, by the sender's
            // last octet.
            let delivered: Arc<[std::sync::atomic::AtomicU64; 4]> = Arc::default();
            let counted = delivered.clone();
            sites
                .into_net()
                .on_refused(move |fact| {
                    if let std::net::IpAddr::V4(from) = fact.from
                        && let Some(n) = counted.get(usize::from(from.octets()[3]).wrapping_sub(2))
                    {
                        n.fetch_add(1, Ordering::Relaxed);
                    }
                })
                .start(&fcx, attachments)?;
            let other = machine(
                &fcx,
                attacher.attach("other").unwrap(),
                Ipv4Addr::new(10, 0, 0, 100),
            );
            let plain = lookup(&other, &fcx, "plain.test").await;
            // Four sandboxes, each a thread with a socket: UDP to the
            // gateway's closed port 9, so each packet gets an ICMP answer
            // and the links carry traffic both ways.
            let progress: [_; 4] =
                std::array::from_fn(|_| Arc::new(std::sync::atomic::AtomicU64::new(0)));
            // The answers each sender reads back.
            let answers: [_; 4] =
                std::array::from_fn(|_| Arc::new(std::sync::atomic::AtomicU64::new(0)));
            let senders: Vec<_> = (0..4u8)
                .map(|i| {
                    let (path, stop, sent) = (world_path.clone(), world_stop.clone(), sent.clone());
                    let attached = attached.clone();
                    let progress = progress[usize::from(i)].clone();
                    let answered = answers[usize::from(i)].clone();
                    std::thread::spawn(move || -> io::Result<()> {
                        let fd = unix::connect(&path)?;
                        let hello = Hello {
                            version: relay::VERSION,
                            mtu: 1500,
                            kind: "tun".into(),
                            name: format!("s{i}"),
                        };
                        unix::send(fd.as_raw_fd(), &Message::Hello(hello).encode(), false)?;
                        let mut buf = vec![0u8; relay::MAX_MESSAGE + 1];
                        let n = unix::recv(fd.as_raw_fd(), &mut buf, false)?;
                        if buf[..n] != [relay::ACCEPT] {
                            return Err(io::Error::other("sender was not accepted"));
                        }
                        attached.send_modify(|n| *n += 1);
                        let p = udp(Ipv4Addr::new(10, 0, 0, 2 + i), 5000, GATEWAY, 9, &[0; 100]);
                        while !stop.load(Ordering::Relaxed) {
                            if let Err(e) =
                                unix::send_parts(fd.as_raw_fd(), &[&[relay::PACKET], &p[..]], false)
                            {
                                return if stop.load(Ordering::Relaxed) {
                                    Ok(())
                                } else {
                                    Err(e)
                                };
                            }
                            sent.send_modify(|n| *n += 1);
                            progress.fetch_add(1, Ordering::Relaxed);
                            loop {
                                let error = match unix::recv(fd.as_raw_fd(), &mut buf, true) {
                                    Ok(0) => io::Error::new(
                                        io::ErrorKind::UnexpectedEof,
                                        "flood socket closed",
                                    ),
                                    Ok(_) => {
                                        if buf[0] == relay::PACKET {
                                            answered.fetch_add(1, Ordering::Relaxed);
                                        }
                                        continue;
                                    }
                                    Err(e) if e.kind() == io::ErrorKind::WouldBlock => break,
                                    Err(e) => e,
                                };
                                return if stop.load(Ordering::Relaxed) {
                                    Ok(())
                                } else {
                                    Err(error)
                                };
                            }
                        }
                        Ok(())
                    })
                })
                .collect();
            senders_tx.send(senders).expect("test thread is waiting");
            // The queues fill in the first moments. After that, the world
            // must not keep growing.
            let start = rss();
            let sent_before = *world_sent.borrow();
            let progress_before = progress.each_ref().map(|n| n.load(Ordering::Relaxed));
            let delivered_before = delivered.each_ref().map(|n| n.load(Ordering::Relaxed));
            let answers_before = answers.each_ref().map(|n| n.load(Ordering::Relaxed));
            let deadline = fcx.now() + Duration::from_secs(30);
            fcx.race(Some(deadline), world_attached.wait_for(|n| *n == 4))
                .await??;
            fcx.race(
                Some(deadline),
                world_sent.wait_for(|n| *n - sent_before > 100_000),
            )
            .await??;
            assert_eq!(*world_attached.borrow(), 4);
            let middle = rss();
            let sent_middle = *world_sent.borrow();
            let progress_middle = progress.each_ref().map(|n| n.load(Ordering::Relaxed));
            let delivered_middle = delivered.each_ref().map(|n| n.load(Ordering::Relaxed));
            let answers_middle = answers.each_ref().map(|n| n.load(Ordering::Relaxed));
            fcx.race(
                Some(fcx.now() + Duration::from_secs(30)),
                world_sent.wait_for(|n| *n - sent_middle > 100_000),
            )
            .await??;
            let end = rss();
            let progress_end = progress.each_ref().map(|n| n.load(Ordering::Relaxed));
            let delivered_end = delivered.each_ref().map(|n| n.load(Ordering::Relaxed));
            let answers_end = answers.each_ref().map(|n| n.load(Ordering::Relaxed));
            let took = timeout(
                &fcx,
                Duration::from_secs(10),
                get(&other, &fcx, plain, "plain.test"),
            )
            .await;
            // Timers fire while the flood runs.
            let slept = timeout(
                &fcx,
                Duration::from_secs(10),
                fcx.sleep(Duration::from_millis(5)),
            )
            .await;
            let full = fcx.run(FullDrops).await;
            world_stop.store(true, Ordering::Relaxed);
            // The flood ran: the senders kept sending while memory was read.
            let flooded = *world_sent.borrow() - sent_before;
            assert!(flooded > 100_000, "only {flooded} packets were sent");
            // Each link reads up to 64 packets per turn, so four symmetric
            // senders should each contribute over 10,000 packets per window.
            for i in 0..4 {
                let first = progress_middle[i] - progress_before[i];
                let second = progress_end[i] - progress_middle[i];
                assert!(
                    delivered_middle[i] > delivered_before[i]
                        && delivered_end[i] > delivered_middle[i],
                    "sandbox {i} did not reach the gateway in both windows"
                );
                assert!(
                    answers_middle[i] > answers_before[i]
                        && answers_end[i] > answers_middle[i],
                    "sandbox {i} did not receive answers in both windows"
                );
                assert!(
                    first > 10_000,
                    "sender {i} sent only {first} packets in the first window"
                );
                assert!(
                    second > 10_000,
                    "sender {i} sent only {second} packets in the second window"
                );
            }
            assert_eq!(*world_attached.borrow(), 4, "a sender was not attached");
            let (first, second) = (middle.saturating_sub(start), end.saturating_sub(middle));
            eprintln!(
                "four sandboxes flooding: +{:.1} MiB, then +{:.1} MiB",
                mib(first),
                mib(second)
            );
            assert!(
                second < 16 << 20,
                "the world kept growing: +{:.1} MiB, then +{:.1} MiB",
                mib(first),
                mib(second)
            );
            assert!(
                first + second < 64 << 20,
                "the world grew by {:.1} MiB",
                mib(first + second)
            );
            assert!(took.is_some(), "the other sandbox was not served");
            // Every sandbox gets service: some of its packets reach the
            // gateway, and some answers come back to it. No sandbox gets
            // more back than it sent. What the fabric dropped at full links
            // shows in the network's count, and is no more than was sent.
            let sent_all: u64 = progress.iter().map(|n| n.load(Ordering::Relaxed)).sum();
            for i in 0..4 {
                let sent = progress[i].load(Ordering::Relaxed);
                let reached = delivered[i].load(Ordering::Relaxed);
                let back = answers[i].load(Ordering::Relaxed);
                eprintln!(
                    "sandbox {i}: sent {sent}, reached the gateway {reached}, answered {back}"
                );
                assert!(reached > 0, "no packet of sandbox {i} reached the network");
                assert!(back > 0, "sandbox {i} got no answer back");
                assert!(
                    reached <= sent && back <= sent,
                    "sandbox {i} got more than it sent"
                );
            }
            eprintln!("dropped at full links: {full}");
            assert!(full > 0, "the full link's drops are counted");
            assert!(full <= sent_all, "more drops than packets sent");
            assert!(slept.is_some(), "a timer did not fire during the flood");
            Err::<(), fictionet::Error>(fictionet::Error::msg("done"))
        }));
        let _ = tx.send(result.map_err(|e| e.to_string()));
    });
    let result = rx.recv_timeout(Duration::from_secs(60));
    stop.store(true, Ordering::Relaxed);
    assert!(
        !matches!(result, Err(std::sync::mpsc::RecvTimeoutError::Timeout)),
        "timed out"
    );
    // Join in the test thread after the world ends: a sender may block on
    // its socket until the world reads it or closes it. Join every sender
    // before checking results, so one failure does not detach the others.
    let joined: Vec<_> = senders_rx
        .recv()
        .unwrap_or_else(|_| panic!("the world ended before spawning senders: {result:?}"))
        .into_iter()
        .map(|sender| sender.join())
        .collect();
    for (i, result) in joined.into_iter().enumerate() {
        result
            .unwrap_or_else(|e| panic!("sender {i} panicked: {e:?}"))
            .unwrap_or_else(|e| panic!("sender {i} failed: {e}"));
    }
    let result = result.expect("world thread did not return a result");
    let _ = std::fs::remove_file(&path);
    assert_eq!(result, Err("done".to_owned()));
}

/// How many packets the run's fabrics dropped at a link with no room for
/// them, as the run's state counts it.
struct FullDrops;

impl fictionet::world::Step<fictionet::AsyncState, fictionet::RunProc> for FullDrops {
    type Output = u64;

    fn step(
        &mut self,
        env: &mut fictionet::world::Env<'_, fictionet::AsyncState, fictionet::RunProc>,
    ) -> Poll<u64> {
        use fictionet::stdlib::network::Network;
        Poll::Ready(env.state().network().full())
    }
}
