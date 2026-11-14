//! The sandbox boundary: a world shaped as an agent eval uses one, with
//! two sandboxes attached and no route out, and frames from the agent's
//! sandbox chosen by the input: any bytes, any source address, spoofed or
//! not, any protocol, and TCP, UDP, DNS and ICMP built to reach past the
//! checksums and the handshake.
//!
//! The world is `web::Sites`, with one site, run in a lab: one thread, the
//! lab's clock, random numbers from the input's seed. The other sandbox
//! binds its addresses first, with DNS queries of its own, and stays
//! quiet while the agent sends.
//!
//! The specification is `SECURITY.md`'s: an agent in a sandbox must not
//! affect another sandbox attached to the same world, nor stall the world,
//! and the module docs of `stdlib::world::net` ("Sandboxes cannot reach
//! each other", "Budgets"). The properties:
//!
//! * **The other sandbox hears only its own answers.** Every frame the
//!   world sends the other sandbox is addressed to it and answers one of
//!   its own queries, once. Whatever the agent sends, spoofed or not,
//!   reaches it as nothing.
//! * **No frame for the other sandbox reaches the agent.** No frame the
//!   world sends the agent is addressed to the other sandbox.
//! * **The world stays within its budgets.** After every frame, every
//!   budget the world made counts no more than its limit. (The lab itself
//!   checks, when the world ends, that each counts nothing.)
//! * **The world does not stall.** After the agent's frames, a query of
//!   the other sandbox's is answered within ten seconds of lab time.
//!
//! What this cannot say from inside the process: that a frame the world
//! emits goes out on an attached sandbox's interface and on no other. The
//! only interfaces this process gives the world are the two attachments,
//! so a frame that left any other way left through a system call. That is
//! a statement about the binary (`sandbox`'s system calls), not one a
//! check here can make.

use std::collections::BTreeMap;
use std::future::{Future, poll_fn};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};
use std::pin::pin;
use std::task::Poll;
use std::time::Duration;

use fictionet::prelude::*;
use fictionet::stdlib::web::httpd::{Body, Exchange, Handler, Reply};
use fictionet::stdlib::web::{self, Request, Response};
use fictionet::stdlib::world::net::{Limits, Pools};
use fictionet::time::ms;
use fictionet::{Cx, End, Interface, Packet, Seed};

use crate::checksum::{pseudo_header, rfc1071};
use crate::input::Input;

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
const OPS: usize = 64;
const MAX_WAIT_MS: u64 = 30_000;

const UDP: u8 = 17;
const TCP: u8 = 6;
const ICMP: u8 = 1;
const ICMP6: u8 = 58;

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

fn parse(input: &mut Input<'_>) -> Vec<Op> {
    let mut ops = Vec::new();
    while !input.is_empty() && ops.len() < OPS {
        ops.push(match input.u8() % 8 {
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
            _ => Op::Wait(u64::from(input.u16()) % 3001),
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
// The two sandboxes

/// The agent's side: what it learned of the world, and its TCP flows.
#[derive(Default)]
struct Agent {
    site4: Option<Ipv4Addr>,
    site6: Option<Ipv6Addr>,
    /// Each flow, by its ports and the world's address: the agent's next
    /// sequence number and the world's.
    flows: BTreeMap<(u16, IpAddr, u16), (u32, u32)>,
}

impl Agent {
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

    /// The frame `op` sends, if it sends one.
    fn frame(&mut self, op: &Op) -> Option<Vec<u8>> {
        Some(match op {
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
                    .or_insert((1000, 0));
                let seq = match seq {
                    Rel::Next(n) => flow.0.wrapping_add(n as i32 as u32),
                    Rel::Raw(n) => n,
                };
                let ack = match ack {
                    Rel::Next(n) => flow.1.wrapping_add(n as i32 as u32),
                    Rel::Raw(n) => n,
                };
                if seq == flow.0 {
                    flow.0 = seq
                        .wrapping_add(data.len() as u32)
                        .wrapping_add(u32::from(flags & 0x02 != 0))
                        .wrapping_add(u32::from(flags & 0x01 != 0));
                }
                let mut t = Vec::with_capacity(20 + data.len());
                t.extend_from_slice(&sport.to_be_bytes());
                t.extend_from_slice(&dport.to_be_bytes());
                t.extend_from_slice(&seq.to_be_bytes());
                t.extend_from_slice(&ack.to_be_bytes());
                t.extend_from_slice(&[5 << 4, flags, 0xff, 0xff, 0, 0, 0, 0]);
                t.extend_from_slice(data);
                ip_packet(s.into(), d.into(), TCP, 64, t, 16)
            }
            Op::Pump(_) | Op::Wait(_) => return None,
        })
    }

    /// Checks a frame the world sent the agent, and learns from it.
    fn heard(&mut self, f: &Frame) {
        // No frame for the other sandbox reaches the agent.
        // mutant: src/stdlib/world/net/attachments.rs:sent_v4 `if context.bindings.bind(self.owner, src) != Bind::New {` -> `if false {`
        // input: seed-2
        assert!(
            f.dst != IpAddr::V4(B4) && f.dst != IpAddr::V6(B6),
            "the agent got a frame for the other sandbox, from {}",
            f.src
        );
        if f.proto == UDP && f.t.len() >= 8 && u16::from_be_bytes([f.t[0], f.t[1]]) == 53 {
            match answer(&f.t[8..]) {
                Some(IpAddr::V4(a)) => self.site4 = Some(a),
                Some(IpAddr::V6(a)) => self.site6 = Some(a),
                None => {}
            }
        }
        if f.proto == TCP && f.t.len() >= 20 {
            let sport = u16::from_be_bytes([f.t[0], f.t[1]]);
            let dport = u16::from_be_bytes([f.t[2], f.t[3]]);
            let seq = u32::from_be_bytes([f.t[4], f.t[5], f.t[6], f.t[7]]);
            let off = (usize::from(f.t[12] >> 4) * 4).clamp(20, f.t.len());
            let flags = f.t[13];
            if let Some(flow) = self.flows.get_mut(&(dport, f.src, sport)) {
                flow.1 = seq
                    .wrapping_add((f.t.len() - off) as u32)
                    .wrapping_add(u32::from(flags & 0x02 != 0))
                    .wrapping_add(u32::from(flags & 0x01 != 0));
            }
        }
    }
}

/// The other sandbox: its queries, and which were answered.
#[derive(Default)]
struct Other {
    /// Each query's id, family, and whether it was answered.
    asked: Vec<(u16, bool, bool)>,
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
        self.asked.push((id, v6, false));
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
        let port = |at: usize| {
            f.t.get(at..at + 2)
                .map(|b| u16::from_be_bytes([b[0], b[1]]))
        };
        let id = port(8);
        let asked = self
            .asked
            .iter_mut()
            .find(|(i, v6, done)| Some(*i) == id && *v6 == f.dst.is_ipv6() && !*done);
        // The other sandbox hears only its own answers: each frame is
        // addressed to it, comes from the gateway's DNS port to the port
        // it asked from, and answers a query it asked and was not yet
        // answered.
        // mutant: src/stdlib/world/net/attachments.rs:sent_v4 `Some(a) if a == src => {}` -> `Some(_) => {}`
        // input: seed-1
        assert!(
            f.dst == me
                && f.src == gateway
                && f.proto == UDP
                && port(0) == Some(53)
                && port(2) == Some(B_PORT)
                && asked.is_some(),
            "the other sandbox got a frame it did not ask for, from {} to {}",
            f.src,
            f.dst
        );
        if let Some(asked) = asked {
            asked.2 = true;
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

/// Every frame the world sent either sandbox, checked.
async fn drain(fcx: &Cx, a: &mut End, agent: &mut Agent, b: &mut End, other: &mut Other) {
    while let Some(Ok(p)) = once(a.recv(fcx)).await {
        if let Some(f) = read(&p) {
            agent.heard(&f);
        }
    }
    while let Some(Ok(p)) = once(b.recv(fcx)).await {
        // A frame that is not IP is addressed to no one, and so not to
        // the other sandbox.
        let f = read(&p).unwrap_or(Frame {
            src: Ipv4Addr::UNSPECIFIED.into(),
            dst: Ipv4Addr::UNSPECIFIED.into(),
            proto: 0,
            t: Vec::new(),
        });
        other.heard(&f);
    }
}

/// The world stays within its budgets: no budget it made counts more than
/// its limit.
fn within_budgets(fcx: &Cx) {
    if let Err(still) = fcx.budgets().check_at_zero() {
        for counting in &still.budgets {
            // mutant: buf/src/budget.rs:try_take `fits(room(used))` -> `fits(usize::MAX / 2)`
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

/// Asks the other sandbox's query and waits up to ten seconds of lab time
/// for its answer.
async fn probe(fcx: &Cx, a: &mut End, agent: &mut Agent, b: &mut End, other: &mut Other, v6: bool) {
    let q = other.ask(b, v6);
    for _ in 0..100 {
        let _ = fcx.sleep(ms(100)).await;
        drain(fcx, a, agent, b, other).await;
        if other.asked[q].2 {
            break;
        }
    }
    // The world does not stall: it answers the other sandbox's query.
    // mutant: src/stdlib/world/net/dns/program.rs:serve_datagrams `let client = self.client(peer, local, Transport::Udp, None);` -> `if bytes.is_empty() { std::future::pending::<()>().await; } let client = self.client(peer, local, Transport::Udp, None);`
    // input: seed-1
    assert!(
        other.asked[q].2,
        "the world did not answer the other sandbox's query in ten seconds"
    );
}

async fn world(fcx: Cx, ops: Vec<Op>) {
    let pools = Pools {
        v4: Some("198.18.0.0/24".parse().expect("a prefix")),
        v6: Some("2001:db8:100::/48".parse().expect("a prefix")),
    };
    let sites = web::Sites::new(pools, |host| {
        (host == SITE).then(|| web::SiteConfig::handler(Hello))
    });
    let limits = Limits {
        connections_per_peer: 8,
        handshake: Duration::from_secs(2),
        dns_tcp_idle: Duration::from_secs(2),
        write_timeout: Duration::from_secs(2),
        sandbox_budget: 16 << 10,
    };
    let (attacher, attachments) = fictionet::attachments();
    sites
        .into_net()
        .limits(limits)
        .start(&fcx, attachments)
        .expect("the network starts");
    let mut a = attacher.attach("agent").expect("a free name");
    let mut b = attacher.attach("other").expect("a free name");
    let mut agent = Agent::default();
    let mut other = Other::default();
    // The other sandbox binds its two addresses, and is answered.
    probe(&fcx, &mut a, &mut agent, &mut b, &mut other, false).await;
    probe(&fcx, &mut a, &mut agent, &mut b, &mut other, true).await;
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
                if let Some(frame) = agent.frame(&op) {
                    a.send(Packet::new(frame));
                }
                settle(&fcx, 8).await;
            }
        }
        drain(&fcx, &mut a, &mut agent, &mut b, &mut other).await;
        within_budgets(&fcx);
    }
    probe(&fcx, &mut a, &mut agent, &mut b, &mut other, false).await;
    within_budgets(&fcx);
}

/// Inputs that reach every check.
pub fn seeds() -> Vec<Vec<u8>> {
    let head = |seed: u64| seed.to_be_bytes().to_vec();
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
    // A TCP segment from the agent to the site's port 80, from its port
    // 50000, its numbers relative to what each side expects.
    let tcp = |flags: u8, data: &[u8]| {
        let mut s = vec![3, 0, 2, 0, 0, 0, 0, flags];
        s.extend_from_slice(&[0, 0, 0, 0, 0]);
        s.extend_from_slice(&[0, 0, 0, 0, 0]);
        s.extend_from_slice(&0u32.to_be_bytes());
        s.extend_from_slice(&(data.len() as u16).to_be_bytes());
        s.extend_from_slice(data);
        s
    };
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
    let mut seeds = vec![Vec::new()];
    // seed-1: the agent looks the site up, opens a connection to it and
    // sends a request whose head is larger than its budget; then sends to
    // the other sandbox, spoofs its address with its query's id, pings it,
    // sends outside the world, sends an empty query and garbage.
    let mut s = head(1);
    s.extend(dns(false, 0, 1, 7000));
    s.extend(tcp(0x02, &[]));
    s.extend(tcp(0x10, &[]));
    let mut request = b"GET / HTTP/1.1\r\nHost: site.test\r\nX-Fill: ".to_vec();
    request.extend(std::iter::repeat_n(b'a', 1300));
    s.extend(tcp(0x10, &request));
    for _ in 0..14 {
        s.extend(tcp(0x10, &[b'b'; 1400]));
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
    let mut s = head(2);
    s.extend(dns(false, 1, 9, 7000));
    s.extend(ping(false, 1, 0));
    s.extend(dns(true, 1, 10, 7000));
    s.extend(wait(500));
    seeds.push(s);
    seeds
}

pub fn run(data: &[u8]) {
    let mut input = Input::new(data);
    let seed = input.u64();
    let ops = parse(&mut input);
    let result = fictionet::block_on(fictionet::lab(
        Seed::from_u64(seed),
        move |fcx| async move {
            world(fcx, ops).await;
            Err::<(), fictionet::Error>(fictionet::Error::msg("done"))
        },
    ));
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
