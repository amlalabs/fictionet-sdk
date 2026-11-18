//! What one operation costs in the IP engine: `engine <workload> <iterations>`.
//! It prints wall time; the instruction count comes from running it under
//! `perf stat -e instructions:u` at R and 2R iterations and taking
//! (I(2R) - I(R)) / R, which leaves out start-up and the packets' creation.
//!
//! Every packet is built once, before the loop; the loop hands the engine a
//! shared handle to it (an `Rc` clone), as a link would hand over a received
//! buffer. The counts include the driver's calls that take the engine's
//! output: what a transport or link above and below does with it is not
//! counted.
//!
//! Workloads:
//! - `receive4`: an IPv4 UDP datagram of 1400 data octets is received,
//!   delivered, taken and released.
//! - `receive6`: the same over IPv6.
//! - `echo4`: an ICMP Echo Request of 56 data octets is received, answered,
//!   encoded and the reply frame taken.
//! - `send4`: a 1400-octet send to an on-link host, the frame taken, at a
//!   fixed clock.
//! - `receive4held`: `receive4` with Q - 1 deliveries held outstanding.
//! - `reassemble4`: a 2800-octet datagram in two fragments is reassembled,
//!   delivered, taken and released; counted per datagram.
//! - `reassemble8`: the same datagram in eight fragments, last first.

use std::hint::black_box;
use std::rc::Rc;
use std::time::Instant;

use fictionet_codec::parse::Span;
use fictionet_engine_ip::{
    Address, Buffer, Config, Held, Ip, LinkCast, List, Local4, Message, Output, Prefix6, Send,
    Set256,
};

#[derive(Clone)]
struct Buf(Rc<[u8]>);

impl AsRef<[u8]> for Buf {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl Buffer for Buf {
    type Draft = Vec<u8>;

    fn draft(len: usize) -> Vec<u8> {
        vec![0; len]
    }

    fn write(draft: &mut Vec<u8>, at: usize, bytes: &[u8]) {
        let end = (at + bytes.len()).min(draft.len());
        if at < end {
            draft[at..end].copy_from_slice(&bytes[..end - at]);
        }
    }

    fn seal(draft: Vec<u8>) -> Self {
        Buf(Rc::from(draft))
    }
}

type Engine = Ip<Buf, 64, 8, 16, 2048>;

const HOST4: [u8; 4] = [192, 0, 2, 1];
const PEER4: [u8; 4] = [192, 0, 2, 7];
const HOST6: [u8; 16] = [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];
const PEER6: [u8; 16] = [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7];

fn config() -> Config {
    let mut local4 = List::<Local4>::EMPTY;
    local4.items[0] = Local4 {
        address: u32::from_be_bytes(HOST4),
        mask: 0xffff_ff00,
    };
    local4.len = 1;
    let mut own6 = List::<u128>::EMPTY;
    own6.items[0] = u128::from_be_bytes(HOST6);
    own6.len = 1;
    let mut on_link6 = List::<Prefix6>::EMPTY;
    on_link6.items[0] = Prefix6 {
        prefix: u128::from_be_bytes(HOST6),
        bits: 64,
    };
    on_link6.len = 1;
    let upper = Set256::EMPTY.with(6).with(17);
    Config {
        local4,
        broadcast4: List::<u32>::EMPTY,
        groups4: List::<u32>::EMPTY,
        own6,
        anycast6: List::<u128>::EMPTY,
        groups6: List::<u128>::EMPTY,
        on_link6,
        gateways4: List::<u32>::EMPTY,
        gateways6: List::<u128>::EMPTY,
        upper4: upper,
        upper6: upper,
        known_option6: Set256::EMPTY,
        mtu4: 9000,
        mtu6: 9000,
        emtu4: 65535,
        emtu6: 65535,
        timeout4: 30000,
        slots: 8,
        mdl_beyond_minute: 0,
        default_ttl: 64,
        default_hop_limit: 64,
        error_rate: 1000,
        error_burst: 100,
        probe_interval: 600000,
        unreachable6: true,
        discover4: false,
        discover6: false,
        pmtu_age: None,
        state_budget: u64::MAX / 2,
    }
}

/// The RFC 1071 checksum to write into a header whose checksum field is zero.
fn checksum(bytes: &[u8]) -> u16 {
    let mut sum = 0u32;
    for w in bytes.chunks(2) {
        let word = if w.len() == 2 {
            u16::from_be_bytes([w[0], w[1]])
        } else {
            u16::from_be_bytes([w[0], 0])
        };
        sum += u32::from(word);
    }
    while sum >> 16 != 0 {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

fn ipv4(protocol: u8, id: u16, flags: u16, payload: &[u8]) -> Vec<u8> {
    let total = 20 + payload.len();
    let mut p = vec![0x45, 0, (total >> 8) as u8, total as u8];
    p.extend_from_slice(&id.to_be_bytes());
    p.extend_from_slice(&flags.to_be_bytes());
    p.extend_from_slice(&[64, protocol, 0, 0]);
    p.extend_from_slice(&PEER4);
    p.extend_from_slice(&HOST4);
    let sum = checksum(&p);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    p.extend_from_slice(payload);
    p
}

fn ipv6(next: u8, payload: &[u8]) -> Vec<u8> {
    let mut p = vec![0x60, 0, 0, 0];
    p.extend_from_slice(&(payload.len() as u16).to_be_bytes());
    p.extend_from_slice(&[next, 64]);
    p.extend_from_slice(&PEER6);
    p.extend_from_slice(&HOST6);
    p.extend_from_slice(payload);
    p
}

fn echo_request() -> Vec<u8> {
    let mut icmp = vec![8, 0, 0, 0, 0x12, 0x34, 0, 1];
    icmp.extend((0..56).map(|i| i as u8));
    let sum = checksum(&icmp);
    icmp[2..4].copy_from_slice(&sum.to_be_bytes());
    ipv4(1, 1, 0, &icmp)
}

fn take_delivery(e: &mut Engine) {
    match e.take_received() {
        Some(Output::Deliver(d, handle)) => {
            black_box(d.payload.len());
            if !e.step(Message::ReleaseDelivery(handle)) {
                panic!("release refused");
            }
        }
        _ => panic!("no delivery"),
    }
}

fn main() {
    let mut args = std::env::args().skip(1);
    let workload = args.next().unwrap_or_else(|| String::from("receive4"));
    let iterations: u64 = args
        .next()
        .and_then(|n| n.parse().ok())
        .unwrap_or(1_000_000);
    let mut e = Box::new(Engine::new(config(), 0).expect("valid configuration"));
    let data: Vec<u8> = (0..2800).map(|i| i as u8).collect();
    let start = Instant::now();
    match workload.as_str() {
        "receive4" => {
            let packet = Buf(Rc::from(ipv4(17, 1, 0x4000, &data[..1400])));
            for _ in 0..iterations {
                assert!(e.step(Message::Packet4(packet.clone(), LinkCast::Unicast)));
                take_delivery(&mut e);
            }
        }
        "receive6" => {
            let packet = Buf(Rc::from(ipv6(17, &data[..1400])));
            for _ in 0..iterations {
                assert!(e.step(Message::Packet6(packet.clone(), false)));
                take_delivery(&mut e);
            }
        }
        "echo4" => {
            let packet = Buf(Rc::from(echo_request()));
            // Echo Replies are not atomic, so each takes an identification
            // for one MDL; the clock moves on as `send4` does.
            let mut now = 0u64;
            for n in 0..iterations {
                if n % 1024 == 1023 {
                    now += 130_000;
                    assert!(e.step(Message::Tick(now)));
                }
                assert!(e.step(Message::Packet4(packet.clone(), LinkCast::Unicast)));
                assert!(e.emit_icmp());
                black_box(e.take_transmitted().expect("a reply"));
            }
        }
        "send4" => {
            // At a fixed clock: the sent history keeps the newest H, so sending
            // never waits for time to pass.
            let payload = Buf(Rc::from(&data[..1400]));
            for _ in 0..iterations {
                let request = Send {
                    source: Address::V4(u32::from_be_bytes(HOST4)),
                    destination: Address::V4(u32::from_be_bytes(PEER4)),
                    protocol: 17,
                    tos: 0,
                    hop_limit: None,
                    dont_fragment: true,
                    options: Held {
                        buf: payload.clone(),
                        span: Span { start: 0, end: 0 },
                    },
                    payload: Held {
                        buf: payload.clone(),
                        span: Span {
                            start: 0,
                            end: 1400,
                        },
                    },
                    receiver_limit: None,
                    initializing: false,
                };
                assert!(e.step(Message::Send(request)));
                black_box(e.take_transmitted().expect("a frame"));
            }
        }
        "receive4held" => {
            // The same as `receive4` with Q - 1 deliveries outstanding: the
            // per-packet cost does not grow with the table's fill.
            let packet = Buf(Rc::from(ipv4(17, 1, 0x4000, &data[..1400])));
            for _ in 0..63 {
                assert!(e.step(Message::Packet4(packet.clone(), LinkCast::Unicast)));
                black_box(e.take_received().expect("a delivery"));
            }
            for _ in 0..iterations {
                assert!(e.step(Message::Packet4(packet.clone(), LinkCast::Unicast)));
                take_delivery(&mut e);
            }
        }
        "reassemble8" => {
            // A 2800-octet datagram in eight fragments of 352 octets (the
            // last 336), arriving last first.
            let pieces: Vec<Buf> = (0..8)
                .rev()
                .map(|k| {
                    let start = k * 352;
                    let end = if k == 7 { 2800 } else { start + 352 };
                    let more = if k == 7 { 0 } else { 0x2000 };
                    Buf(Rc::from(ipv4(
                        17,
                        11,
                        more | (start / 8) as u16,
                        &data[start..end],
                    )))
                })
                .collect();
            for _ in 0..iterations {
                for p in &pieces {
                    assert!(e.step(Message::Packet4(p.clone(), LinkCast::Unicast)));
                }
                take_delivery(&mut e);
            }
        }
        "reassemble4" => {
            let first = Buf(Rc::from(ipv4(17, 9, 0x2000, &data[..1400])));
            let second = Buf(Rc::from(ipv4(17, 9, 1400 / 8, &data[1400..])));
            for _ in 0..iterations {
                assert!(e.step(Message::Packet4(first.clone(), LinkCast::Unicast)));
                assert!(e.step(Message::Packet4(second.clone(), LinkCast::Unicast)));
                take_delivery(&mut e);
            }
        }
        other => panic!("unknown workload {other}"),
    }
    let elapsed = start.elapsed();
    println!(
        "{workload}: {iterations} in {:?}, {:.1} ns each; engine {} bytes, message {}, output {}, frame {}",
        elapsed,
        elapsed.as_nanos() as f64 / iterations as f64,
        std::mem::size_of::<Engine>(),
        std::mem::size_of::<Message<Buf>>(),
        std::mem::size_of::<Output<Buf>>(),
        std::mem::size_of::<fictionet_engine_ip::Frame<Buf>>(),
    );
    println!(
        "items: delivery {}, fragment {}, reassembly {}, sent {}, icmp {}, path {}, route {}, recent {}, address {}",
        std::mem::size_of::<fictionet_engine_ip::Delivery<Buf>>(),
        std::mem::size_of::<fictionet_engine_ip::Fragment<Buf>>(),
        std::mem::size_of::<fictionet_engine_ip::Reassembly<Buf>>(),
        std::mem::size_of::<fictionet_engine_ip::Sent<Buf>>(),
        std::mem::size_of::<fictionet_engine_ip::IcmpOutgoing<Buf>>(),
        std::mem::size_of::<fictionet_engine_ip::PathMtu>(),
        std::mem::size_of::<fictionet_engine_ip::Route>(),
        std::mem::size_of::<fictionet_engine_ip::Recent>(),
        std::mem::size_of::<Address>(),
    );
}
