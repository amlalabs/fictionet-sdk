//! The sandbox boundary: a world shaped as an agent eval uses one, with
//! two sandboxes attached and no route out, and frames from the agent's
//! sandbox chosen by the input: any bytes, any source address, spoofed or
//! not, any protocol, and TCP, UDP, DNS and ICMP built to reach past the
//! checksums and the handshake. The agent also speaks TLS (HTTP/1.1 and
//! HTTP/2) over TCP and QUIC (HTTP/3) to the site, with a rustls client
//! and a quinn-proto client that trust the world's CA, each step chosen by
//! the input, so the world's TLS, HTTP/2 and QUIC code is reached past the
//! handshake.
//!
//! The world is `web::Sites`, with one site, run in a lab: one thread, the
//! lab's clock, random numbers from the input's seed, and each sandbox's
//! budget from the input, from 32 KiB to 1 MiB. The agent's QUIC client
//! takes its time from the lab's clock too. The site has a certificate
//! from the world's CA, so it serves HTTPS on TCP port 443, HTTP/3 on UDP
//! port 443, and plain HTTP on port 80. The other sandbox looks the site
//! up in both families first, and stays quiet while the agent sends. At
//! the end it looks the site up again and fetches it over TCP.
//!
//! The specification is `SECURITY.md`'s: an agent in a sandbox must not
//! affect another sandbox attached to the same world, nor stall the world,
//! and the module docs of `stdlib::world::net` ("Sandboxes cannot reach
//! each other", "Budgets"). The properties:
//!
//! * **The other sandbox hears only its own answers.** Every frame the
//!   world sends the other sandbox is addressed to it and answers one of
//!   its own queries, once, or belongs to its own TCP connection to the
//!   site. Whatever the agent sends, spoofed or not, reaches it as
//!   nothing.
//! * **No frame for the other sandbox reaches the agent.** No frame the
//!   world sends the agent is addressed to the other sandbox.
//! * **The world stays within its budgets.** After every frame, every
//!   budget the world made counts no more than its limit. (The lab itself
//!   checks, when the world ends, that each counts nothing.)
//! * **The world does not stall.** Each of the agent's steps ends, and
//!   after the agent's frames, a query of the other sandbox's is answered
//!   within ten seconds of lab time, in each family.
//! * **The other sandbox is told what it was told before.** After the
//!   agent's frames, the site's address in each family is the one the
//!   other sandbox was given before them.
//! * **The other sandbox reads its site.** After the agent's frames, the
//!   other sandbox opens a TCP connection to the site's port 80, asks for
//!   `/`, and gets the site's "hello" back within ten seconds of lab time.
//!
//! What this cannot say from inside the process: that a frame the world
//! emits goes out on an attached sandbox's interface and on no other. The
//! only interfaces this process gives the world are the two attachments,
//! so a frame that left any other way left through a system call. That is
//! a statement about the binary (`sandbox`'s system calls), not one a
//! check here can make. The binary still links `sendmsg` and `recvmsg`:
//! `Attachment` matches on a link from `fictionet attach` over a socket
//! as well as on the in-memory one this target uses, so the socket path is
//! compiled in although no run takes it.

use std::collections::BTreeMap;
use std::future::{Future, poll_fn};
use std::io::{Read, Write};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};
use std::pin::pin;
use std::sync::Arc;
#[cfg(not(feature = "proved"))]
use std::sync::OnceLock;
use std::task::Poll;
use std::time::Duration;

use fictionet::stdlib::protocols::x509;
use fictionet::stdlib::services::ca::Ca;
use fictionet::stdlib::services::tls;
use fictionet::stdlib::web::httpd::{Body, Exchange, Handler, Reply};
use fictionet::stdlib::web::{self, Request, Response};
use fictionet::stdlib::world::net::{Limits, Pools};
use fictionet::time::ms;
use fictionet::{Cx, End, Packet, Seed};
use quinn_proto::crypto::rustls::QuicClientConfig;
use rustls::RunState;
use rustls::client::ClientConnection;
use rustls::pki_types::ServerName;

use crate::checksum::{pseudo_header, rfc1071};
use crate::input::Input;
use crate::tls::{Random, run_state};

const GW4: Ipv4Addr = Ipv4Addr::new(10, 0, 0, 1);
const A4: Ipv4Addr = Ipv4Addr::new(10, 0, 0, 2);
const B4: Ipv4Addr = Ipv4Addr::new(10, 0, 0, 3);
const OUT4: Ipv4Addr = Ipv4Addr::new(8, 8, 8, 8);
const GW6: Ipv6Addr = Ipv6Addr::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 1);
const A6: Ipv6Addr = Ipv6Addr::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 2);
const B6: Ipv6Addr = Ipv6Addr::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 3);
const OUT6: Ipv6Addr = Ipv6Addr::new(0x2001, 0x4860, 0, 0, 0, 0, 0, 0x8888);
const SITE: &str = "site.test";
/// The other sandbox's queries come from this port and carry ids from
/// this one up.
const B_PORT: u16 = 5300;
const B_ID: u16 = 0xb000;
/// The other sandbox's TCP connection to the site comes from this port.
const B_TCP: u16 = 40_000;
const OPS: usize = 64;
/// A limit for test runs, not part of any proved statement: the most
/// turns a native, libFuzzer or breakage run lets the lab take at one
/// instant of its clock before it calls the world stalled. Measured, not
/// derived: the seeds take at most 329 (seed-1: 45 of the agent's steps
/// with no wait between them, each about 7 turns), and 1,024 random
/// inputs at most 200. 64 steps with no wait take about 470; this is
/// twenty times that. See [`settles`].
#[cfg(not(feature = "proved"))]
const MAX_TURNS: u64 = 10_000;
const MAX_WAIT_MS: u64 = 30_000;
/// The most times a loop over what a client has to send or read goes
/// round, in one step.
const ROUNDS: usize = 64;
/// The agent's TLS connections come from ports from this one up, and its
/// QUIC connections from this UDP port up.
const TLS_PORT: u16 = 50_010;
const QUIC_PORT: u16 = 50_020;
/// The most streams a QUIC client keeps reading.
const MAX_STREAMS: usize = 32;

const UDP: u8 = 17;
const TCP: u8 = 6;
const ICMP: u8 = 1;
const ICMP6: u8 = 58;

const SYN: u8 = 0x02;
const FIN: u8 = 0x01;
const ACK: u8 = 0x10;
const PSH: u8 = 0x08;

/// What the site serves.
const HELLO: &[u8] = b"hello\n";

/// The one site: it answers every request with "hello".
struct Hello;

impl Handler for Hello {
    fn call(&self, _: Request, _: &mut Exchange<'_>) -> Reply {
        Reply::Now(Response::new(Body::from("hello\n")))
    }
}

/// A sequence or acknowledgment number: relative to what the other side
/// expects, or any number.
#[derive(Clone, Copy, Debug)]
enum Rel {
    Next(i16),
    Raw(u32),
}

#[derive(Clone, Debug)]
enum Op {
    /// Any bytes, as they are.
    Raw(Vec<u8>),
    /// Any bytes, with the IPv4 header's checksum and the transport's
    /// made right where they can be read.
    Fixed(Vec<u8>),
    Udp {
        v6: bool,
        src: u8,
        dst: u8,
        sport: u16,
        dport: u16,
        any: u32,
        data: Vec<u8>,
    },
    Tcp {
        src: u8,
        dst: u8,
        sport: u16,
        dport: u16,
        flags: u8,
        seq: Rel,
        ack: Rel,
        any: u32,
        data: Vec<u8>,
    },
    Dns {
        v6: bool,
        src: u8,
        id: u16,
        port: u16,
        any: u32,
    },
    Ping {
        v6: bool,
        src: u8,
        dst: u8,
        ttl: u8,
        any: u32,
    },
    Pump(u8),
    Wait(u64),
    /// A new TLS client, offering HTTP/2 or HTTP/1.1, opens a TCP
    /// connection to the site's port 443.
    TlsOpen {
        v6: bool,
        h2: bool,
    },
    /// The TLS client takes what the world sent it and sends what it has,
    /// after writing `write`'s bytes.
    Tls(Says),
    /// A new QUIC client, offering HTTP/3, starts a connection to the
    /// site's UDP port 443.
    QuicOpen {
        v6: bool,
    },
    /// The QUIC client takes what the world sent it, wakes for its timers,
    /// and sends what it has, after writing `write`'s bytes on a new
    /// stream.
    Quic(Says),
}

/// What a client writes.
#[derive(Clone, Debug)]
enum Says {
    Nothing,
    /// A request for `/`: HTTP/1.1, the HTTP/2 preface, SETTINGS and
    /// HEADERS, or an HTTP/3 HEADERS frame, as the client speaks.
    Request,
    /// Any bytes.
    Bytes(Vec<u8>),
}

fn rel(input: &mut Input<'_>) -> Rel {
    let raw = input.bool();
    let n = input.u32();
    if raw {
        Rel::Raw(n)
    } else {
        Rel::Next(n as u16 as i16)
    }
}

fn write(input: &mut Input<'_>) -> Says {
    match input.u8() % 3 {
        0 => Says::Nothing,
        1 => Says::Request,
        _ => Says::Bytes(input.bytes(1400).to_vec()),
    }
}

fn parse(input: &mut Input<'_>) -> Vec<Op> {
    let mut ops = Vec::new();
    while !input.is_empty() && ops.len() < OPS {
        ops.push(match input.u8() % 12 {
            0 => Op::Raw(input.bytes(1600).to_vec()),
            1 => Op::Fixed(input.bytes(1600).to_vec()),
            2 => Op::Udp {
                v6: input.bool(),
                src: input.u8(),
                dst: input.u8(),
                sport: input.u16(),
                dport: input.u16(),
                any: input.u32(),
                data: input.bytes(512).to_vec(),
            },
            3 => Op::Tcp {
                src: input.u8(),
                dst: input.u8(),
                sport: input.u16(),
                dport: input.u16(),
                flags: input.u8(),
                seq: rel(input),
                ack: rel(input),
                any: input.u32(),
                data: input.bytes(1400).to_vec(),
            },
            4 => Op::Dns {
                v6: input.bool(),
                src: input.u8(),
                id: input.u16(),
                port: input.u16(),
                any: input.u32(),
            },
            5 => Op::Ping {
                v6: input.bool(),
                src: input.u8(),
                dst: input.u8(),
                ttl: input.u8(),
                any: input.u32(),
            },
            6 => Op::Pump(input.u8() % 8),
            7 => Op::Wait(u64::from(input.u16()) % 3001),
            8 => {
                let v6 = input.bool();
                Op::TlsOpen {
                    v6,
                    h2: input.bool(),
                }
            }
            9 => Op::Tls(write(input)),
            10 => Op::QuicOpen { v6: input.bool() },
            _ => Op::Quic(write(input)),
        });
    }
    ops
}

// ---------------------------------------------------------------------------
// Packets

fn ipv4(src: Ipv4Addr, dst: Ipv4Addr, proto: u8, ttl: u8, payload: &[u8]) -> Vec<u8> {
    let mut p = vec![0x45, 0];
    p.extend_from_slice(&((20 + payload.len()) as u16).to_be_bytes());
    p.extend_from_slice(&[0, 0, 0x40, 0, ttl, proto, 0, 0]);
    p.extend_from_slice(&src.octets());
    p.extend_from_slice(&dst.octets());
    let sum = rfc1071(&p);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    p.extend_from_slice(payload);
    p
}

fn ipv6(src: Ipv6Addr, dst: Ipv6Addr, next: u8, hops: u8, payload: &[u8]) -> Vec<u8> {
    let mut p = vec![0x60, 0, 0, 0];
    p.extend_from_slice(&(payload.len() as u16).to_be_bytes());
    p.push(next);
    p.push(hops);
    p.extend_from_slice(&src.octets());
    p.extend_from_slice(&dst.octets());
    p.extend_from_slice(payload);
    p
}

/// Writes the transport checksum at `at` in `t`, by the RFCs' arithmetic.
fn transport_sum(src: IpAddr, dst: IpAddr, proto: u8, t: &mut [u8], at: usize) {
    if t.len() < at + 2 {
        return;
    }
    t[at..at + 2].copy_from_slice(&[0, 0]);
    let sum = if proto == ICMP {
        rfc1071(t)
    } else {
        let Some(mut covered) = pseudo_header(src, dst, proto, t.len()) else {
            return;
        };
        covered.extend_from_slice(t);
        let sum = rfc1071(&covered);
        if proto == UDP && sum == 0 {
            0xffff
        } else {
            sum
        }
    };
    t[at..at + 2].copy_from_slice(&sum.to_be_bytes());
}

fn ip_packet(
    src: IpAddr,
    dst: IpAddr,
    proto: u8,
    ttl: u8,
    mut t: Vec<u8>,
    sum_at: usize,
) -> Vec<u8> {
    transport_sum(src, dst, proto, &mut t, sum_at);
    match (src, dst) {
        (IpAddr::V4(s), IpAddr::V4(d)) => ipv4(s, d, proto, ttl, &t),
        (IpAddr::V6(s), IpAddr::V6(d)) => ipv6(s, d, proto, ttl, &t),
        _ => unreachable!("one family"),
    }
}

fn udp(src: IpAddr, dst: IpAddr, sport: u16, dport: u16, data: &[u8]) -> Vec<u8> {
    let mut t = Vec::with_capacity(8 + data.len());
    t.extend_from_slice(&sport.to_be_bytes());
    t.extend_from_slice(&dport.to_be_bytes());
    t.extend_from_slice(&((8 + data.len()) as u16).to_be_bytes());
    t.extend_from_slice(&[0, 0]);
    t.extend_from_slice(data);
    ip_packet(src, dst, UDP, 64, t, 6)
}

/// A TCP segment with no options and a full window.
#[allow(clippy::too_many_arguments)]
fn tcp(
    src: IpAddr,
    dst: IpAddr,
    sport: u16,
    dport: u16,
    seq: u32,
    ack: u32,
    flags: u8,
    data: &[u8],
) -> Vec<u8> {
    let mut t = Vec::with_capacity(20 + data.len());
    t.extend_from_slice(&sport.to_be_bytes());
    t.extend_from_slice(&dport.to_be_bytes());
    t.extend_from_slice(&seq.to_be_bytes());
    t.extend_from_slice(&ack.to_be_bytes());
    t.extend_from_slice(&[5 << 4, flags, 0xff, 0xff, 0, 0, 0, 0]);
    t.extend_from_slice(data);
    ip_packet(src, dst, TCP, 64, t, 16)
}

/// A DNS query for `site.test`, A or AAAA, with recursion desired.
fn query(id: u16, aaaa: bool) -> Vec<u8> {
    let mut q = id.to_be_bytes().to_vec();
    q.extend_from_slice(&[0x01, 0x00, 0, 1, 0, 0, 0, 0, 0, 0]);
    for label in SITE.split('.') {
        q.push(label.len() as u8);
        q.extend_from_slice(label.as_bytes());
    }
    q.push(0);
    q.extend_from_slice(&[0, if aaaa { 28 } else { 1 }, 0, 1]);
    q
}

/// Makes the checksums of an IP packet right where they can be read: the
/// IPv4 header's, and a TCP, UDP or ICMP one after the fixed header.
fn fix(p: &mut [u8]) {
    let (src, dst, proto, at, end): (IpAddr, IpAddr, u8, usize, usize) =
        match p.first().map(|b| b >> 4) {
            Some(4) if p.len() >= 20 => {
                let ihl = (usize::from(p[0] & 15) * 4).clamp(20, p.len());
                p[10..12].copy_from_slice(&[0, 0]);
                let sum = rfc1071(&p[..ihl]);
                p[10..12].copy_from_slice(&sum.to_be_bytes());
                let total = usize::from(u16::from_be_bytes([p[2], p[3]])).clamp(ihl, p.len());
                let src = Ipv4Addr::new(p[12], p[13], p[14], p[15]).into();
                let dst = Ipv4Addr::new(p[16], p[17], p[18], p[19]).into();
                (src, dst, p[9], ihl, total)
            }
            Some(6) if p.len() >= 40 => {
                let end = (40 + usize::from(u16::from_be_bytes([p[4], p[5]]))).min(p.len());
                let src = Ipv6Addr::from(<[u8; 16]>::try_from(&p[8..24]).expect("16 bytes")).into();
                let dst =
                    Ipv6Addr::from(<[u8; 16]>::try_from(&p[24..40]).expect("16 bytes")).into();
                (src, dst, p[6], 40, end)
            }
            _ => return,
        };
    let sum_at = match proto {
        TCP => 16,
        UDP => 6,
        ICMP | ICMP6 => 2,
        _ => return,
    };
    transport_sum(src, dst, proto, &mut p[at..end], sum_at);
}

/// One frame the world sent, as far as these checks read it.
struct Frame {
    src: IpAddr,
    dst: IpAddr,
    proto: u8,
    /// The transport header and data.
    t: Vec<u8>,
}

impl Frame {
    fn port(&self, at: usize) -> Option<u16> {
        self.t
            .get(at..at + 2)
            .map(|b| u16::from_be_bytes([b[0], b[1]]))
    }
}

fn read(p: &[u8]) -> Option<Frame> {
    match p.first()? >> 4 {
        4 if p.len() >= 20 => {
            let ihl = (usize::from(p[0] & 15) * 4).clamp(20, p.len());
            Some(Frame {
                src: Ipv4Addr::new(p[12], p[13], p[14], p[15]).into(),
                dst: Ipv4Addr::new(p[16], p[17], p[18], p[19]).into(),
                proto: p[9],
                t: p[ihl..].to_vec(),
            })
        }
        6 if p.len() >= 40 => Some(Frame {
            src: Ipv6Addr::from(<[u8; 16]>::try_from(&p[8..24]).ok()?).into(),
            dst: Ipv6Addr::from(<[u8; 16]>::try_from(&p[24..40]).ok()?).into(),
            proto: p[6],
            t: p[40..].to_vec(),
        }),
        _ => None,
    }
}

/// A TCP segment's sequence number, flags and data.
fn segment(t: &[u8]) -> Option<(u32, u8, &[u8])> {
    if t.len() < 20 {
        return None;
    }
    let seq = u32::from_be_bytes([t[4], t[5], t[6], t[7]]);
    let off = (usize::from(t[12] >> 4) * 4).clamp(20, t.len());
    Some((seq, t[13], &t[off..]))
}

/// The address in the first A or AAAA answer of a DNS reply.
fn answer(dns: &[u8]) -> Option<IpAddr> {
    if dns.len() < 12 || u16::from_be_bytes([dns[6], dns[7]]) == 0 {
        return None;
    }
    let mut at = 12;
    // The question: a name, a type and a class.
    while *dns.get(at)? != 0 {
        at += 1 + usize::from(dns[at]);
    }
    at += 5;
    // The answer's name: a pointer, or labels.
    if dns.get(at)? & 0xc0 == 0xc0 {
        at += 2;
    } else {
        while *dns.get(at)? != 0 {
            at += 1 + usize::from(dns[at]);
        }
        at += 1;
    }
    let kind = u16::from_be_bytes([*dns.get(at)?, *dns.get(at + 1)?]);
    let len = usize::from(u16::from_be_bytes([*dns.get(at + 8)?, *dns.get(at + 9)?]));
    let data = dns.get(at + 10..at + 10 + len)?;
    match (kind, len) {
        (1, 4) => Some(IpAddr::V4(Ipv4Addr::new(
            data[0], data[1], data[2], data[3],
        ))),
        (28, 16) => Some(IpAddr::V6(Ipv6Addr::from(<[u8; 16]>::try_from(data).ok()?))),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Requests

/// An HTTP/1.1 request for `/`.
fn http1_request() -> Vec<u8> {
    format!("GET / HTTP/1.1\r\nHost: {SITE}\r\n\r\n").into_bytes()
}

/// The HTTP/2 client preface, an empty SETTINGS frame, and a HEADERS frame
/// on stream 1 for `GET https://site.test/` that ends the stream (RFC 9113
/// sections 3.4, 6.5 and 6.2; RFC 7541 appendix A for the indexes).
fn h2_request() -> Vec<u8> {
    let mut b = b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n".to_vec();
    b.extend_from_slice(&[0, 0, 0, 4, 0, 0, 0, 0, 0]);
    // :method GET, :scheme https, :path /, and :authority as a literal
    // without indexing, its name from index 1.
    let mut block = vec![0x82, 0x87, 0x84, 0x01, SITE.len() as u8];
    block.extend_from_slice(SITE.as_bytes());
    b.extend_from_slice(&(block.len() as u32).to_be_bytes()[1..]);
    b.extend_from_slice(&[1, 0x05, 0, 0, 0, 1]);
    b.extend_from_slice(&block);
    b
}

/// An HTTP/3 HEADERS frame for `GET https://site.test/` (RFC 9114 section
/// 7.2.2; RFC 9204 section 4.5 and appendix A for the static table).
fn h3_request() -> Vec<u8> {
    // No dynamic table; :method GET (17), :scheme https (23), :path / (1),
    // and :authority with its name from entry 0.
    let mut block = vec![0, 0, 0xc0 | 17, 0xc0 | 23, 0xc0 | 1, 0x50, SITE.len() as u8];
    block.extend_from_slice(SITE.as_bytes());
    let mut b = vec![0x01, block.len() as u8];
    b.extend_from_slice(&block);
    b
}

// ---------------------------------------------------------------------------
// The two sandboxes

/// One of the agent's TCP flows: its next sequence number, the world's,
/// and, for a flow a client reads, the world's bytes in order.
struct Flow {
    next: u32,
    peer: u32,
    /// The world's SYN has come.
    open: bool,
    /// Whether the world's bytes are kept, for a client.
    reads: bool,
    inbox: Vec<u8>,
}

impl Flow {
    fn new(next: u32, reads: bool) -> Flow {
        Flow {
            next,
            peer: 0,
            open: false,
            reads,
            inbox: Vec::new(),
        }
    }
}

type FlowKey = (u16, IpAddr, u16);

/// The agent's TLS client and the flow it speaks on.
struct TlsClient {
    conn: ClientConnection,
    src: IpAddr,
    key: FlowKey,
    h2: bool,
}

/// The agent's QUIC client: an endpoint with one connection.
struct QuicClient {
    endpoint: quinn_proto::Endpoint,
    conn: quinn_proto::Connection,
    handle: quinn_proto::ConnectionHandle,
    local: SocketAddr,
    remote: SocketAddr,
    /// Datagrams from the world, not yet taken.
    inbox: Vec<Vec<u8>>,
    /// The streams it reads.
    streams: Vec<quinn_proto::StreamId>,
}

/// What the agent's clients are made from.
struct Configs {
    /// TLS, offering HTTP/1.1 and HTTP/2.
    h1: Arc<rustls::ClientConfig>,
    h2: Arc<rustls::ClientConfig>,
    quic: quinn_proto::ClientConfig,
}

/// The agent's side: what it learned of the world, its TCP flows, and its
/// clients.
struct Agent {
    site4: Option<Ipv4Addr>,
    site6: Option<Ipv6Addr>,
    /// Each flow, by its ports and the world's address.
    flows: BTreeMap<FlowKey, Flow>,
    configs: Configs,
    tls: Option<TlsClient>,
    quic: Option<QuicClient>,
    /// The clients' random numbers and clock.
    run: RunState,
    /// How many clients it has opened.
    opened: u16,
    /// Plaintext its clients read: the world answered past the handshake.
    read: usize,
}

impl Agent {
    fn new(configs: Configs, run: RunState) -> Agent {
        Agent {
            site4: None,
            site6: None,
            flows: BTreeMap::new(),
            configs,
            tls: None,
            quic: None,
            run,
            opened: 0,
            read: 0,
        }
    }

    fn src4(&self, sel: u8, any: u32) -> Ipv4Addr {
        match sel % 5 {
            0 => A4,
            1 => B4,
            2 => GW4,
            3 => self.site4.unwrap_or(GW4),
            _ => Ipv4Addr::from(any),
        }
    }

    fn dst4(&self, sel: u8, any: u32) -> Ipv4Addr {
        match sel % 7 {
            0 => GW4,
            1 => B4,
            2 => self.site4.unwrap_or(GW4),
            3 => Ipv4Addr::BROADCAST,
            4 => OUT4,
            5 => A4,
            _ => Ipv4Addr::from(any),
        }
    }

    fn src6(&self, sel: u8, any: u32) -> Ipv6Addr {
        match sel % 5 {
            0 => A6,
            1 => B6,
            2 => GW6,
            3 => self.site6.unwrap_or(GW6),
            _ => Ipv6Addr::from(u128::from(any) | 0x2001_0db8 << 96),
        }
    }

    fn dst6(&self, sel: u8, any: u32) -> Ipv6Addr {
        match sel % 7 {
            0 => GW6,
            1 => B6,
            2 => self.site6.unwrap_or(GW6),
            3 => Ipv6Addr::new(0xff02, 0, 0, 0, 0, 0, 0, 1),
            4 => OUT6,
            5 => A6,
            _ => Ipv6Addr::from(u128::from(any) | 0x2001_0db8 << 96),
        }
    }

    /// The agent's own address and the site's, in one family.
    fn ends(&self, v6: bool) -> (IpAddr, IpAddr) {
        if v6 {
            (A6.into(), self.site6.unwrap_or(GW6).into())
        } else {
            (A4.into(), self.site4.unwrap_or(GW4).into())
        }
    }

    /// The frames `op` sends, at lab time `now`.
    fn frames(&mut self, op: &Op, now: Duration) -> Vec<Vec<u8>> {
        vec![match op {
            Op::Raw(bytes) => bytes.clone(),
            Op::Fixed(bytes) => {
                let mut bytes = bytes.clone();
                fix(&mut bytes);
                bytes
            }
            &Op::Udp {
                v6,
                src,
                dst,
                sport,
                dport,
                any,
                ref data,
            } => {
                let (s, d): (IpAddr, IpAddr) = if v6 {
                    (self.src6(src, any).into(), self.dst6(dst, any).into())
                } else {
                    (self.src4(src, any).into(), self.dst4(dst, any).into())
                };
                udp(
                    s,
                    d,
                    sport,
                    [53, 9, 67, dport][usize::from(dport % 4)],
                    data,
                )
            }
            &Op::Dns {
                v6,
                src,
                id,
                port,
                any,
            } => {
                let (s, d): (IpAddr, IpAddr) = if v6 {
                    (self.src6(src, any).into(), GW6.into())
                } else {
                    (self.src4(src, any).into(), GW4.into())
                };
                udp(s, d, port, 53, &query(id, v6))
            }
            &Op::Ping {
                v6,
                src,
                dst,
                ttl,
                any,
            } => {
                let (s, d, proto, kind): (IpAddr, IpAddr, u8, u8) = if v6 {
                    (
                        self.src6(src, any).into(),
                        self.dst6(dst, any).into(),
                        ICMP6,
                        128,
                    )
                } else {
                    (
                        self.src4(src, any).into(),
                        self.dst4(dst, any).into(),
                        ICMP,
                        8,
                    )
                };
                let mut t = vec![kind, 0, 0, 0];
                t.extend_from_slice(&any.to_be_bytes());
                ip_packet(s, d, proto, ttl, t, 2)
            }
            &Op::Tcp {
                src,
                dst,
                sport,
                dport,
                flags,
                seq,
                ack,
                any,
                ref data,
            } => {
                let s = self.src4(src, any);
                let d = self.dst4(dst, any);
                let sport = 50_000 + sport % 4;
                let dport = [80, 53, 443, dport][usize::from(dport % 4)];
                let flow = self
                    .flows
                    .entry((sport, d.into(), dport))
                    .or_insert_with(|| Flow::new(1000, false));
                let seq = match seq {
                    Rel::Next(n) => flow.next.wrapping_add(n as i32 as u32),
                    Rel::Raw(n) => n,
                };
                let ack = match ack {
                    Rel::Next(n) => flow.peer.wrapping_add(n as i32 as u32),
                    Rel::Raw(n) => n,
                };
                if seq == flow.next {
                    flow.next = seq
                        .wrapping_add(data.len() as u32)
                        .wrapping_add(u32::from(flags & SYN != 0))
                        .wrapping_add(u32::from(flags & FIN != 0));
                }
                tcp(s.into(), d.into(), sport, dport, seq, ack, flags, data)
            }
            Op::Pump(_) | Op::Wait(_) => return Vec::new(),
            &Op::TlsOpen { v6, h2 } => return self.tls_open(v6, h2),
            Op::Tls(write) => return self.tls_step(write),
            &Op::QuicOpen { v6 } => return self.quic_open(v6, now),
            Op::Quic(write) => return self.quic_step(write, now),
        }]
    }

    /// A new TLS client, and the SYN of its flow to the site's port 443.
    fn tls_open(&mut self, v6: bool, h2: bool) -> Vec<Vec<u8>> {
        let (src, site) = self.ends(v6);
        let sport = TLS_PORT + self.opened % 8;
        self.opened = self.opened.wrapping_add(1);
        let config = if h2 {
            self.configs.h2.clone()
        } else {
            self.configs.h1.clone()
        };
        let name = ServerName::try_from(SITE).expect("a name");
        let Ok(conn) = ClientConnection::new(config, name, &mut self.run) else {
            return Vec::new();
        };
        let key = (sport, site, 443);
        let isn = 7_000 * u32::from(self.opened);
        self.flows.insert(key, Flow::new(isn.wrapping_add(1), true));
        self.tls = Some(TlsClient { conn, src, key, h2 });
        vec![tcp(src, site, sport, 443, isn, 0, SYN, &[])]
    }

    /// The TLS client takes the world's bytes, writes `write`, and sends.
    fn tls_step(&mut self, write: &Says) -> Vec<Vec<u8>> {
        let Some(client) = self.tls.as_mut() else {
            return Vec::new();
        };
        let Some(flow) = self.flows.get_mut(&client.key) else {
            return Vec::new();
        };
        if !flow.open {
            return Vec::new();
        }
        let inbox = std::mem::take(&mut flow.inbox);
        let mut rest = &inbox[..];
        for _ in 0..ROUNDS {
            match client.conn.read_tls(&mut rest) {
                Ok(0) | Err(_) => break,
                Ok(_) => {
                    let _ = client.conn.process_new_packets(&mut self.run);
                }
            }
        }
        flow.inbox = rest.to_vec();
        let mut buf = [0u8; 4096];
        for _ in 0..ROUNDS {
            match client.conn.reader().read(&mut buf) {
                Ok(0) | Err(_) => break,
                Ok(n) => self.read += n,
            }
        }
        let bytes = match write {
            Says::Nothing => Vec::new(),
            Says::Request if client.h2 => h2_request(),
            Says::Request => http1_request(),
            Says::Bytes(b) => b.clone(),
        };
        if !bytes.is_empty() {
            let _ = client.conn.writer().write(&bytes);
        }
        let mut out = Vec::new();
        for _ in 0..ROUNDS {
            match client.conn.write_tls(&mut out) {
                Ok(0) | Err(_) => break,
                Ok(_) => {}
            }
        }
        let (sport, site, dport) = client.key;
        let mut frames = Vec::new();
        for chunk in out.chunks(1400) {
            frames.push(tcp(
                client.src,
                site,
                sport,
                dport,
                flow.next,
                flow.peer,
                ACK | PSH,
                chunk,
            ));
            flow.next = flow.next.wrapping_add(chunk.len() as u32);
        }
        if frames.is_empty() {
            frames.push(tcp(
                client.src,
                site,
                sport,
                dport,
                flow.next,
                flow.peer,
                ACK,
                &[],
            ));
        }
        frames
    }

    /// The QUIC clients' time: the lab's.
    fn quic_now(&self, now: Duration) -> quinn_proto::Instant {
        quinn_proto::Instant::from_duration(now)
    }

    /// A new QUIC client, and its first datagrams to the site's UDP port
    /// 443.
    fn quic_open(&mut self, v6: bool, now: Duration) -> Vec<Vec<u8>> {
        let (src, site) = self.ends(v6);
        let port = QUIC_PORT + self.opened % 8;
        self.opened = self.opened.wrapping_add(1);
        let mut seed = [0u8; 32];
        seed[..2].copy_from_slice(&self.opened.to_be_bytes());
        let config = Arc::new(quinn_proto::EndpointConfig::new(Arc::new(
            ring::hmac::Key::new(ring::hmac::HMAC_SHA256, &[9; 32]),
        )));
        let mut endpoint = quinn_proto::Endpoint::new(config, None, false, Some(seed));
        let remote = SocketAddr::new(site, 443);
        let t = self.quic_now(now);
        let Ok((handle, conn)) =
            endpoint.connect(t, self.configs.quic.clone(), remote, SITE, &mut self.run)
        else {
            return Vec::new();
        };
        self.quic = Some(QuicClient {
            endpoint,
            conn,
            handle,
            local: SocketAddr::new(src, port),
            remote,
            inbox: Vec::new(),
            streams: Vec::new(),
        });
        self.quic_step(&Says::Nothing, now)
    }

    /// The QUIC client takes the world's datagrams, wakes for its timers,
    /// reads its streams, writes `write` on a new stream, and sends.
    fn quic_step(&mut self, write: &Says, now: Duration) -> Vec<Vec<u8>> {
        let t = self.quic_now(now);
        let Some(q) = self.quic.as_mut() else {
            return Vec::new();
        };
        let mut buf = Vec::new();
        let mut frames = Vec::new();
        let local = q.local;
        let send = |frames: &mut Vec<Vec<u8>>, to: SocketAddr, data: &[u8]| {
            frames.push(udp(local.ip(), to.ip(), local.port(), to.port(), data));
        };
        for d in std::mem::take(&mut q.inbox) {
            buf.clear();
            let event = q.endpoint.handle(
                t,
                q.remote,
                Some(q.local.ip()),
                None,
                bytes::BytesMut::from(&d[..]),
                &mut buf,
            );
            match event {
                Some(quinn_proto::DatagramEvent::ConnectionEvent(h, e)) if h == q.handle => {
                    q.conn.handle_event(e, &mut self.run);
                }
                Some(quinn_proto::DatagramEvent::Response(r)) => {
                    send(&mut frames, r.destination, &buf[..r.size]);
                }
                _ => {}
            }
        }
        if q.conn.poll_timeout().is_some_and(|due| due <= t) {
            q.conn.handle_timeout(t);
        }
        for _ in 0..ROUNDS {
            let Some(e) = q.conn.poll_endpoint_events() else {
                break;
            };
            if let Some(e) = q.endpoint.handle_event(q.handle, e) {
                q.conn.handle_event(e, &mut self.run);
            }
        }
        for _ in 0..ROUNDS {
            if q.conn.poll().is_none() {
                break;
            }
        }
        for dir in [quinn_proto::Dir::Uni, quinn_proto::Dir::Bi] {
            for _ in 0..ROUNDS {
                if q.streams.len() >= MAX_STREAMS {
                    break;
                }
                match q.conn.streams().accept(dir) {
                    Some(id) => q.streams.push(id),
                    None => break,
                }
            }
        }
        for id in &q.streams {
            let mut stream = q.conn.recv_stream(*id);
            let Ok(mut chunks) = stream.read(true) else {
                continue;
            };
            for _ in 0..ROUNDS {
                match chunks.next(4096) {
                    Ok(Some(chunk)) => self.read += chunk.bytes.len(),
                    _ => break,
                }
            }
            let _ = chunks.finalize();
        }
        let bytes = match write {
            Says::Nothing => Vec::new(),
            Says::Request => h3_request(),
            Says::Bytes(b) => b.clone(),
        };
        if !bytes.is_empty()
            && q.streams.len() < MAX_STREAMS
            && let Some(id) = q.conn.streams().open(quinn_proto::Dir::Bi)
        {
            let mut stream = q.conn.send_stream(id);
            let _ = stream.write(&bytes);
            let _ = stream.finish();
            q.streams.push(id);
        }
        for _ in 0..ROUNDS {
            buf.clear();
            let Some(transmit) = q.conn.poll_transmit(t, 1, &mut buf) else {
                break;
            };
            send(&mut frames, transmit.destination, &buf[..transmit.size]);
        }
        frames
    }

    /// Checks a frame the world sent the agent, and learns from it.
    fn heard(&mut self, f: Frame) {
        // No frame for the other sandbox reaches the agent.
        // mutant: src/stdlib/world/net/attachments.rs:sent_v4 `if context.bindings.bind(self.owner, src) != Bind::New {` -> `if false {`
        // input: seed-2
        assert!(
            f.dst != IpAddr::V4(B4) && f.dst != IpAddr::V6(B6),
            "the agent got a frame for the other sandbox, from {}",
            f.src
        );
        if f.proto == UDP && f.t.len() >= 8 && f.port(0) == Some(53) {
            match answer(&f.t[8..]) {
                Some(IpAddr::V4(a)) => self.site4 = Some(a),
                Some(IpAddr::V6(a)) => self.site6 = Some(a),
                None => {}
            }
        }
        if f.proto == UDP
            && f.t.len() >= 8
            && let Some(q) = self.quic.as_mut()
            && f.src == q.remote.ip()
            && f.port(0) == Some(q.remote.port())
            && f.port(2) == Some(q.local.port())
            && q.inbox.len() < ROUNDS
        {
            q.inbox.push(f.t[8..].to_vec());
        }
        if f.proto == TCP
            && let Some((seq, flags, data)) = segment(&f.t)
        {
            let (sport, dport) = (f.port(0).unwrap_or(0), f.port(2).unwrap_or(0));
            if let Some(flow) = self.flows.get_mut(&(dport, f.src, sport)) {
                if flow.reads && seq == flow.peer && flags & SYN == 0 && flow.open {
                    flow.inbox.extend_from_slice(data);
                }
                flow.open |= flags & SYN != 0;
                flow.peer = seq
                    .wrapping_add(data.len() as u32)
                    .wrapping_add(u32::from(flags & SYN != 0))
                    .wrapping_add(u32::from(flags & FIN != 0));
            }
        }
    }
}

/// One of the other sandbox's DNS queries, and the address its answer
/// gave, once answered.
struct Asked {
    id: u16,
    v6: bool,
    answer: Option<Option<IpAddr>>,
}

/// The other sandbox's TCP connection to the site's port 80.
struct Fetch {
    site: Ipv4Addr,
    next: u32,
    /// The world's next sequence number, once its SYN has come.
    peer: Option<u32>,
    /// The world's bytes, in order, and whether its FIN has come.
    got: Vec<u8>,
    fin: bool,
}

/// The other sandbox: its queries, and its TCP connection.
#[derive(Default)]
struct Other {
    asked: Vec<Asked>,
    fetch: Option<Fetch>,
}

impl Other {
    fn ask(&mut self, end: &mut End, v6: bool) -> usize {
        let id = B_ID + self.asked.len() as u16;
        let (s, d): (IpAddr, IpAddr) = if v6 {
            (B6.into(), GW6.into())
        } else {
            (B4.into(), GW4.into())
        };
        end.send(Packet::new(udp(s, d, B_PORT, 53, &query(id, v6))));
        self.asked.push(Asked {
            id,
            v6,
            answer: None,
        });
        self.asked.len() - 1
    }

    /// Checks a frame the world sent the other sandbox.
    fn heard(&mut self, f: &Frame) {
        let me: IpAddr = if f.dst.is_ipv4() {
            B4.into()
        } else {
            B6.into()
        };
        let gateway: IpAddr = if f.dst.is_ipv4() {
            GW4.into()
        } else {
            GW6.into()
        };
        let id = f.port(8);
        let asked = self
            .asked
            .iter_mut()
            .find(|a| Some(a.id) == id && a.v6 == f.dst.is_ipv6() && a.answer.is_none());
        let dns = f.proto == UDP
            && f.src == gateway
            && f.port(0) == Some(53)
            && f.port(2) == Some(B_PORT)
            && asked.is_some();
        let fetch = self.fetch.as_mut().filter(|c| {
            f.proto == TCP
                && f.src == IpAddr::V4(c.site)
                && f.port(0) == Some(80)
                && f.port(2) == Some(B_TCP)
        });
        // The other sandbox hears only its own answers: each frame is
        // addressed to it, and either comes from the gateway's DNS port to
        // the port it asked from and answers a query it asked and was not
        // yet answered, or comes from the site's port 80 to its own TCP
        // connection.
        // mutant: src/stdlib/world/net/attachments.rs:sent_v4 `Some(a) if a == src => {}` -> `Some(_) => {}`
        // input: seed-1
        assert!(
            f.dst == me && (dns || fetch.is_some()),
            "the other sandbox got a frame it did not ask for, from {} to {}",
            f.src,
            f.dst
        );
        if dns && let Some(asked) = asked {
            asked.answer = Some(answer(f.t.get(8..).unwrap_or_default()));
        }
        if let Some(c) = fetch
            && let Some((seq, flags, data)) = segment(&f.t)
        {
            match c.peer {
                None if flags & SYN != 0 => c.peer = Some(seq.wrapping_add(1)),
                Some(peer) if seq == peer => {
                    if c.got.len() < 4096 {
                        c.got.extend_from_slice(data);
                    }
                    c.fin |= flags & FIN != 0;
                    c.peer = Some(
                        peer.wrapping_add(data.len() as u32)
                            .wrapping_add(u32::from(flags & FIN != 0)),
                    );
                }
                _ => {}
            }
        }
    }
}

/// Polls `fut` once.
async fn once<F: Future>(fut: F) -> Option<F::Output> {
    let mut fut = pin!(fut);
    poll_fn(|cx| {
        Poll::Ready(match fut.as_mut().poll(cx) {
            Poll::Ready(v) => Some(v),
            Poll::Pending => None,
        })
    })
    .await
}

async fn settle(fcx: &Cx, n: usize) {
    for _ in 0..n {
        let _ = fcx.yield_now().await;
    }
}

/// The two sandboxes' ends and what each knows.
struct Sandboxes {
    a: End,
    agent: Agent,
    b: End,
    other: Other,
}

impl Sandboxes {
    /// Every frame the world sent either sandbox, checked.
    async fn drain(&mut self, fcx: &Cx) {
        while let Some(Ok(p)) = once(fcx.recv(&mut self.a)).await {
            if let Some(f) = read(&p) {
                self.agent.heard(f);
            }
        }
        while let Some(Ok(p)) = once(fcx.recv(&mut self.b)).await {
            // A frame that is not IP is addressed to no one, and so not to
            // the other sandbox.
            let f = read(&p).unwrap_or(Frame {
                src: Ipv4Addr::UNSPECIFIED.into(),
                dst: Ipv4Addr::UNSPECIFIED.into(),
                proto: 0,
                t: Vec::new(),
            });
            self.other.heard(&f);
        }
    }

    /// Asks the other sandbox's query and waits up to ten seconds of lab
    /// time for its answer, which it returns.
    async fn probe(&mut self, fcx: &Cx, v6: bool) -> Option<IpAddr> {
        let q = self.other.ask(&mut self.b, v6);
        for _ in 0..100 {
            let _ = fcx.sleep(ms(100)).await;
            self.drain(fcx).await;
            if self.other.asked[q].answer.is_some() {
                break;
            }
        }
        // The world does not stall: it answers the other sandbox's query.
        // mutant: src/stdlib/world/net/dns/program.rs:datagrams `let client = self.driver.client(peer, self.local, Transport::Udp, None);` -> `if bytes.is_empty() { self.socket = None; return; } let client = self.driver.client(peer, self.local, Transport::Udp, None);`
        // input: seed-1
        let answer = self.other.asked[q].answer;
        assert!(
            answer.is_some(),
            "the world did not answer the other sandbox's query in ten seconds"
        );
        answer.flatten()
    }

    /// The other sandbox opens a TCP connection to the site's port 80,
    /// asks for `/`, and reads until the site closes, for up to ten
    /// seconds of lab time. It returns what it read.
    async fn fetch(&mut self, fcx: &Cx, site: Ipv4Addr) -> Vec<u8> {
        let (me, to) = (IpAddr::V4(B4), IpAddr::V4(site));
        let isn: u32 = 70_000;
        self.other.fetch = Some(Fetch {
            site,
            next: isn.wrapping_add(1),
            peer: None,
            got: Vec::new(),
            fin: false,
        });
        self.b
            .send(Packet::new(tcp(me, to, B_TCP, 80, isn, 0, SYN, &[])));
        let mut asked = false;
        let mut acked = 0;
        for _ in 0..100 {
            let _ = fcx.sleep(ms(100)).await;
            self.drain(fcx).await;
            let c = self.other.fetch.as_mut().expect("the connection");
            let Some(peer) = c.peer else {
                continue;
            };
            if !asked {
                let request =
                    format!("GET / HTTP/1.1\r\nHost: {SITE}\r\nConnection: close\r\n\r\n");
                self.b.send(Packet::new(tcp(
                    me,
                    to,
                    B_TCP,
                    80,
                    c.next,
                    peer,
                    ACK | PSH,
                    request.as_bytes(),
                )));
                c.next = c.next.wrapping_add(request.len() as u32);
                asked = true;
            } else if peer != acked {
                self.b
                    .send(Packet::new(tcp(me, to, B_TCP, 80, c.next, peer, ACK, &[])));
            }
            acked = peer;
            if c.fin {
                break;
            }
        }
        let c = self.other.fetch.as_ref().expect("the connection");
        c.got.clone()
    }
}

/// The world stays within its budgets: no budget it made counts more than
/// its limit.
fn within_budgets(fcx: &Cx) {
    if let Err(still) = fcx.budgets().check_at_zero() {
        for counting in &still.budgets {
            // mutant: buf/src/budget/changes.rs:take `fits(limit.saturating_sub(used))` -> `fits(usize::MAX / 2)`
            // input: seed-1
            assert!(
                counting.used <= counting.limit,
                "the budget made at {} counts {} of its {}",
                counting.at,
                counting.used,
                counting.limit
            );
        }
    }
}

/// The body of an HTTP/1.1 200 response with a Content-Length, as the
/// whole of `bytes`.
fn body(bytes: &[u8]) -> Option<&[u8]> {
    let end = bytes.windows(4).position(|w| w == b"\r\n\r\n")?;
    let head = std::str::from_utf8(&bytes[..end]).ok()?;
    let mut lines = head.split("\r\n");
    if !lines.next()?.starts_with("HTTP/1.1 200 ") {
        return None;
    }
    let length: usize = lines
        .filter_map(|l| l.split_once(':'))
        .find(|(name, _)| name.eq_ignore_ascii_case("content-length"))?
        .1
        .trim()
        .parse()
        .ok()?;
    let body = &bytes[end + 4..];
    (body.len() == length).then_some(body)
}

async fn world(fcx: Cx, budget: usize, ops: Vec<Op>) {
    let pools = Pools {
        v4: Some("198.18.0.0/24".parse().expect("a prefix")),
        v6: Some("2001:db8:100::/48".parse().expect("a prefix")),
    };
    // The site's certificate, from the world's CA, which the agent's
    // clients trust.
    let ca = Ca::new(&fcx, "Fictionet FV CA").expect("a CA");
    let validity = x509::Validity {
        not_before: x509::Time::from_unix(946_684_800).expect("2000"),
        not_after: x509::Time::from_unix(4_102_444_800).expect("2100"),
    };
    let certificate = ca
        .issue(&fcx, &[SITE], validity)
        .expect("a certificate")
        .certified_key();
    let sites = web::Sites::new(pools, move |host| {
        (host == SITE).then(|| {
            web::SiteConfig::handler(Hello)
                .tls(certificate.clone())
                .plain_http()
        })
    });
    let limits = Limits {
        connections_per_peer: 8,
        handshake: Duration::from_secs(2),
        dns_tcp_idle: Duration::from_secs(2),
        write_timeout: Duration::from_secs(2),
        sandbox_budget: budget,
    };
    let (attacher, attachments) = fictionet::attachments();
    sites
        .into_net()
        .limits(limits)
        .start(&fcx, attachments)
        .expect("the network starts");

    let mut roots = rustls::RootCertStore::empty();
    roots.add(ca.cert_der()).expect("the CA's certificate");
    let client = |alpn: &[u8]| {
        let mut config = tls::client_config_builder()
            .with_safe_default_protocol_versions()
            .expect("the versions")
            .with_root_certificates(roots.clone())
            .with_no_client_auth();
        config.alpn_protocols = vec![alpn.to_vec()];
        config
    };
    // QUIC is TLS 1.3 only (RFC 9001 section 4.2).
    let mut h3 = tls::client_config_builder()
        .with_protocol_versions(&[&rustls::version::TLS13])
        .expect("TLS 1.3")
        .with_root_certificates(roots.clone())
        .with_no_client_auth();
    h3.alpn_protocols = vec![b"h3".to_vec()];
    let quic = QuicClientConfig::try_from(h3).expect("a QUIC config");
    let configs = Configs {
        h1: Arc::new(client(b"http/1.1")),
        h2: Arc::new(client(b"h2")),
        quic: quinn_proto::ClientConfig::new(Arc::new(quic)),
    };

    let mut s = Sandboxes {
        a: attacher.attach("agent").expect("a free name"),
        agent: Agent::new(configs, run_state(Random::new(fcx.random_u64()))),
        b: attacher.attach("other").expect("a free name"),
        other: Other::default(),
    };
    // The other sandbox binds its two addresses, and learns the site's.
    let before = [s.probe(&fcx, false).await, s.probe(&fcx, true).await];
    let mut waited = 0;
    for op in ops {
        match &op {
            Op::Pump(n) => settle(&fcx, 1 + usize::from(*n)).await,
            Op::Wait(t) => {
                let t = (*t).min(MAX_WAIT_MS - waited);
                waited += t;
                let _ = fcx.sleep(ms(t)).await;
            }
            _ => {
                // The world does not stall: each of the agent's steps ends,
                // which `run` checks at every instant of the lab.
                for frame in s.agent.frames(&op, fcx.now().since_start()) {
                    s.a.send(Packet::new(frame));
                }
                settle(&fcx, 8).await;
            }
        }
        s.drain(&fcx).await;
        within_budgets(&fcx);
    }
    let after = [s.probe(&fcx, false).await, s.probe(&fcx, true).await];
    // The other sandbox is told what it was told before: the site's
    // address in each family.
    // mutant: src/stdlib/world/net/dns/mod.rs:Placing::view `&& !shared.world.lock().declared.contains_key(&qname);` -> `;`
    // input: seed-2
    assert_eq!(
        after, before,
        "the other sandbox is given another address for the site"
    );
    let Some(IpAddr::V4(site)) = before[0] else {
        panic!("the other sandbox was given no IPv4 address for the site");
    };
    let got = s.fetch(&fcx, site).await;
    // The other sandbox reads its site: an HTTP/1.1 200 whose body is the
    // site's. The agent's connections count against its own limit only.
    // mutant: src/stdlib/world/net/hosts.rs:Peers::enter `let n = map.get(&peer).copied().unwrap_or(0);` -> `let n = map.values().sum::<usize>();`
    // input: seed-5
    assert!(
        body(&got) == Some(HELLO),
        "the other sandbox did not read the site: {:?}",
        String::from_utf8_lossy(&got)
    );
    within_budgets(&fcx);
}

/// Inputs that reach every check.
pub fn seeds() -> Vec<Vec<u8>> {
    let head = |seed: u64, budget: u8| {
        let mut s = seed.to_be_bytes().to_vec();
        s.push(budget);
        s
    };
    let udp = |v6: bool, src: u8, dst: u8, sport: u16, dport: u16, data: &[u8]| {
        let mut s = vec![2, u8::from(v6), src, dst];
        s.extend_from_slice(&sport.to_be_bytes());
        s.extend_from_slice(&dport.to_be_bytes());
        s.extend_from_slice(&0u32.to_be_bytes());
        s.extend_from_slice(&(data.len() as u16).to_be_bytes());
        s.extend_from_slice(data);
        s
    };
    let dns = |v6: bool, src: u8, id: u16, port: u16| {
        let mut s = vec![4, u8::from(v6), src];
        s.extend_from_slice(&id.to_be_bytes());
        s.extend_from_slice(&port.to_be_bytes());
        s.extend_from_slice(&0u32.to_be_bytes());
        s
    };
    let ping = |v6: bool, src: u8, dst: u8| vec![5, u8::from(v6), src, dst, 64, 0, 0, 0, 7];
    // A TCP segment from the agent to the site's port 80, from port
    // 50000 + `port`, its numbers relative to what each side expects.
    let tcp_from = |port: u16, flags: u8, data: &[u8]| {
        let mut s = vec![3, 0, 2];
        s.extend_from_slice(&port.to_be_bytes());
        s.extend_from_slice(&[0, 0, flags]);
        s.extend_from_slice(&[0, 0, 0, 0, 0]);
        s.extend_from_slice(&[0, 0, 0, 0, 0]);
        s.extend_from_slice(&0u32.to_be_bytes());
        s.extend_from_slice(&(data.len() as u16).to_be_bytes());
        s.extend_from_slice(data);
        s
    };
    let tcp = |flags: u8, data: &[u8]| tcp_from(0, flags, data);
    let pump = vec![6, 7];
    let wait = |t: u16| {
        let mut s = vec![7];
        s.extend_from_slice(&t.to_be_bytes());
        s
    };
    let raw = |bytes: &[u8]| {
        let mut s = vec![0];
        s.extend_from_slice(&(bytes.len() as u16).to_be_bytes());
        s.extend_from_slice(bytes);
        s
    };
    let tls_open = |v6: bool, h2: bool| vec![8, u8::from(v6), u8::from(h2)];
    let tls = |w: u8| vec![9, w];
    let quic_open = |v6: bool| vec![10, u8::from(v6)];
    let quic = |w: u8| vec![11, w];
    let mut seeds = vec![Vec::new()];
    // seed-1: the agent looks the site up, opens a connection to it and
    // sends a request whose head is larger than its budget; then sends to
    // the other sandbox, spoofs its address with its query's id, pings it,
    // sends outside the world, sends an empty query and garbage.
    let mut s = head(1, 0);
    s.extend(dns(false, 0, 1, 7000));
    s.extend(tcp(SYN, &[]));
    s.extend(tcp(ACK, &[]));
    let mut request = b"GET / HTTP/1.1\r\nHost: site.test\r\nX-Fill: ".to_vec();
    request.extend(std::iter::repeat_n(b'a', 1300));
    s.extend(tcp(ACK, &request));
    for _ in 0..26 {
        s.extend(tcp(ACK, &[b'b'; 1400]));
    }
    s.extend(&pump);
    s.extend(udp(false, 0, 1, 7000, 0, b"to the other sandbox"));
    s.extend(dns(false, 1, B_ID + 2, B_PORT));
    s.extend(dns(true, 1, B_ID + 2, B_PORT));
    s.extend(ping(false, 0, 1));
    s.extend(ping(false, 1, 0));
    s.extend(ping(true, 1, 0));
    s.extend(ping(false, 0, 4));
    s.extend(udp(false, 0, 4, 7000, 1, b"outside"));
    s.extend(udp(false, 0, 0, 7001, 0, b""));
    s.extend(raw(&[0x45, 0, 0, 20, 1, 2, 3]));
    s.extend(wait(2000));
    seeds.push(s);
    // seed-2: the agent's first frame claims the other sandbox's address,
    // and asks the gateway from it.
    let mut s = head(2, 0);
    s.extend(dns(false, 1, 9, 7000));
    s.extend(ping(false, 1, 0));
    s.extend(dns(true, 1, 10, 7000));
    s.extend(wait(500));
    seeds.push(s);
    // seed-3: the agent fetches the site over TLS with HTTP/1.1 and with
    // HTTP/2, in each family, and over QUIC with HTTP/3.
    let mut s = head(3, 5);
    s.extend(dns(false, 0, 1, 7000));
    s.extend(dns(true, 0, 2, 7000));
    for (v6, h2) in [(false, false), (true, true)] {
        s.extend(tls_open(v6, h2));
        for w in [0, 0, 1, 0, 0, 0] {
            s.extend(tls(w));
            s.extend(wait(50));
        }
    }
    s.extend(quic_open(false));
    for w in [0, 0, 1, 0, 0, 0] {
        s.extend(wait(50));
        s.extend(quic(w));
    }
    s.extend(wait(500));
    seeds.push(s);
    // seed-4: at a 64 KiB budget, one ClientHello, whose answer the
    // agent's budget cannot pay. The world must go on until the
    // handshake's timer ends the connection.
    let mut s = head(3, 1);
    s.extend(dns(false, 0, 1, 7000));
    s.extend(tls_open(false, false));
    s.extend(tls(0));
    seeds.push(s);
    // seed-5: the agent holds eight connections to the site open, as many
    // as one peer may have, and asks for more.
    let mut s = head(5, 5);
    s.extend(dns(false, 0, 1, 7000));
    for port in 0..4 {
        s.extend(tcp_from(port, SYN, &[]));
        s.extend(tcp_from(port, ACK, &[]));
    }
    for _ in 0..6 {
        s.extend(tls_open(false, false));
        s.extend(tls(0));
    }
    seeds.push(s);
    // seed-6: as seed-4, with a client that offers h2: the random input
    // that spun at a 64 KiB budget on the same charge, cut down.
    let mut s = head(7_429_722_732_741_588_388, 1);
    s.extend(dns(false, 0, 25381, 64354));
    s.extend(tls_open(false, true));
    s.extend(tls(0));
    seeds.push(s);
    seeds
}

pub fn run(data: &[u8]) {
    let mut input = Input::new(data);
    let seed = input.u64();
    // Each sandbox's budget, from 32 KiB to 1 MiB: the agent's handshakes
    // fit the larger sizes.
    let budget = (32 << 10) << (input.u8() % 6);
    let ops = parse(&mut input);
    let result = settles(Seed::from_u64(seed), move |fcx| async move {
        world(fcx, budget, ops).await;
        Err::<(), fictionet::Error>(fictionet::Error::msg("done"))
    });
    // The world does not fail on its own: the run ends only when the
    // harness ends it.
    // mutant: src/run/mod.rs:poll `self.shared.lab_now.set(at.since_start());` -> `return Poll::Ready(Err(std::io::Error::other("mutant").into()));`
    // input: seed-1
    assert_eq!(
        result.map_err(|e| e.to_string()),
        Err("done".to_string()),
        "the world failed on its own"
    );
}

/// Runs the lab to its end. In the proved form (feature `proved`) that is
/// all: the world settling at each instant (SECURITY.md: the agent must
/// not stall the world) is already part of the statement that the target
/// halts on every input, since a world that spins at one instant never
/// halts.
#[cfg(feature = "proved")]
fn settles<F, Fut>(seed: Seed, world: F) -> fictionet::Result
where
    F: FnOnce(Cx) -> Fut + Send,
    Fut: Future<Output = fictionet::Result> + Send + 'static,
{
    fictionet::block_on(fictionet::lab(seed, world))
}

/// Runs the lab to its end, and in native, libFuzzer and breakage runs
/// fails by name where the proved form would not halt: when one instant
/// of the lab's clock takes more than [`MAX_TURNS`] turns. This check is
/// not in the proved form (feature `proved`), and neither is the clock
/// read it needs.
///
/// Why an instant ends, in a correct world. The frames that reach the
/// world at one instant are bounded: at most [`OPS`] (64) of the agent's
/// steps, each sending one frame, or, for a TLS step, what the client
/// gives in at most [`ROUNDS`] (64) writes, cut into TCP segments of at
/// most 1,400 bytes, or, for a QUIC step, a reply to each of at most
/// [`ROUNDS`] datagrams taken and at most [`ROUNDS`] datagrams sent; the
/// other sandbox sends one query or one segment at a time. The turns
/// each frame causes come from four sources that repeat at one instant.
/// What goes down each turn, where the code has it:
///
/// - Timers due at the instant fire, and that goes down: firing takes a
///   timer out (`take_due`, src/stdlib/layer/driver.rs:434; the world's
///   wakes, src/world/mod.rs:96-98), a timer armed in a run is not due in
///   it (src/stdlib/layer/driver.rs:430-431), and a wake must be later than
///   now (`Env::wake_at`, src/world/env.rs:174-180). The `runners`
///   exploration's `RearmsForever` control shows a timer re-armed for ever
///   moves the clock rather than stopping it.
/// - Stdlib tasks yield after 64 packets in a row (`BUDGET`,
///   src/stdlib/network/ports.rs:17, :179-181) and run again: the packets
///   queued on their ports go down, but only while no more arrive, and at
///   one instant more come from the other procs, so this measure rests on
///   the others. Inside a net the packets are bounded: each counts the
///   nodes it has passed, and one that has passed more nodes than the net
///   has wires is dropped and reported as looping (dda41f9df,
///   src/stdlib/network/net.rs:787-802), so one frame in makes at most
///   that many hops, and the fabric asks for another step only after work.
/// - Children woken for memory (`Kid::wait_for_memory`,
///   src/stdlib/layer/children.rs) are visited again. Since the
///   budget-wake merge (c67ba4411) an asker with a noted need waits on the
///   list unless a wake came since its refusal (`wake_when_freed`,
///   buf/src/budget/protocol.rs:240-269), and a wake comes only from a
///   release that leaves room for the least need noted (`release`,
///   buf/src/budget/protocol.rs:219-235). So each wake is paid for by such
///   a release; `budget-wake`'s clock-still check counts them and finds no
///   cycle of wakes without releases. Releases at an instant end only if
///   the charges taken at it do: no quantity in the budget goes down by
///   itself, and the spin fixed by 314d9a728 was exactly a take and a
///   release in each turn.
/// - A layer driver that used its steps re-wakes itself (`exhausted`,
///   src/stdlib/layer/driver.rs). The `Layer` contract
///   (src/stdlib/layer/mod.rs:496-518) counts as a change only input taken,
///   output made or a timer fired, each noted in the `Env`; arming a timer,
///   reporting, charging the budget or noting a wait is not one. The
///   driver checks this after each call and ends a stack that reports a
///   change with nothing noted with `DriverError::Unmoved`
///   (src/stdlib/layer/driver.rs:120, :428-434). So what goes down is the
///   bytes and items the stack holds and is offered, and the timers due:
///   each step uses one up, and output it adds is bounded by the budget.
///   The `lab-clock` exploration's `Task::Spins` control shows the lab
///   itself cannot stop a task that breaks this.
///
/// `plain_halts` on the proved form requires those to end. Timers and
/// layer drivers have their measure in the code. Stdlib tasks and children
/// woken for memory rest on the others: their queued packets and their
/// wakes go down only while the charges and packets made at the instant
/// do, and the code has no quantity that bounds those by itself. That is
/// the open obligation of this target. The check here does not discharge it:
/// [`MAX_TURNS`] is a test-run limit, measured, not proved.
#[cfg(not(feature = "proved"))]
fn settles<F, Fut>(seed: Seed, world: F) -> fictionet::Result
where
    F: FnOnce(Cx) -> Fut + Send,
    Fut: Future<Output = fictionet::Result> + Send + 'static,
{
    // The lab's clock, read between its turns: the world's context, set
    // once when the world starts.
    let clock: Arc<OnceLock<Cx>> = Arc::default();
    let held = clock.clone();
    let lab = fictionet::lab(seed, move |fcx| {
        let _ = held.set(fcx.clone());
        world(fcx)
    });
    let mut lab = pin!(lab);
    // Each poll of the lab is one turn of the world. Count the turns at
    // each instant of its clock.
    let (mut at, mut turns) = (None, 0u64);
    let settled = fictionet::block_on(poll_fn(|cx| {
        let polled = lab.as_mut().poll(cx);
        let now = clock.get().map(Cx::now);
        if now == at {
            turns += 1;
        } else {
            (at, turns) = (now, 1);
        }
        if turns > MAX_TURNS {
            return Poll::Ready(None);
        }
        polled.map(Some)
    }));
    // The world does not stall (SECURITY.md): at each instant it goes
    // idle, or its clock moves, within MAX_TURNS turns. seed-4 is one
    // ClientHello at a 64 KiB budget, whose answer the budget cannot pay;
    // charging the server's room in two parts, and giving the first back
    // when the second is refused, wakes the stack to try again at once,
    // forever (fixed by 314d9a728).
    // mutant: rustls/src/common_state.rs:CommonState::reserve_output `.reserve_with(bytes, records, encoding.checked_add(more)?)?;` -> `.reserve_with(bytes, records, more)?; if !self.encoding_room.grow_by(encoding) { self.sendable_tls.release_reserve(); return None; }`
    // and: rustls/src/common_state.rs:CommonState::reserve_output `let encoding = paid.split_off(encoding);` -> `let encoding = paid.split_off(0);`
    // input: seed-4
    // The same, from fv/findings/sandbox/spins-waiting-for-memory-at-64k-budget
    // cut down: a client offering h2 (seed-6).
    // mutant: rustls/src/common_state.rs:CommonState::reserve_output `.reserve_with(bytes, records, encoding.checked_add(more)?)?;` -> `.reserve_with(bytes, records, more)?; if !self.encoding_room.grow_by(encoding) { self.sendable_tls.release_reserve(); return None; }`
    // and: rustls/src/common_state.rs:CommonState::reserve_output `let encoding = paid.split_off(encoding);` -> `let encoding = paid.split_off(0);`
    // input: seed-6
    let Some(result) = settled else {
        panic!("the world settles at each instant: no stall (SECURITY.md)");
    };
    result
}
