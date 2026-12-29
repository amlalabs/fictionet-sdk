//! Whether `Stack::configure` leaves IP's host configuration as it was
//! up to the point where it sets the IPv4 gateway: right after
//! `install_routes` and `Ip::configured`, `ip.host.config` equals the
//! configuration before the call, every field. Also whether the gateway
//! after the whole call is the one the call names.
//!
//! The configuration at that point is inside `configure`, so the test
//! keeps the steps that led to each call and replays them on a second
//! stack built the same way. On the second stack it then runs the steps
//! `configure` runs on IP before the gateway, calling the same functions
//! (`Host::take_redirect4`, `Host::add4`, `install_routes`,
//! `Ip::configured`), and reads the configuration there. The link steps of
//! `configure` in between touch only the link. The replayed stack is
//! compared with the stack it copies before each check.
//!
//! Each seed draws a stack (IP or Ethernet medium, a few MTUs) and a run of
//! steps on it: many `configure` calls with 1 or 2 IPv4 addresses (/8 to
//! /32), gateways (0, the host's own, on the network, off it, broadcasts),
//! static routes (through neighbours, the host's own address, expiring),
//! IPv6 default routers, `any_ip` and loopback on and off, reassembly
//! timeouts, the clock moving, and Redirects the host follows and holds
//! when the next call comes.

extern crate std;

use std::collections::BTreeMap;
use std::{boxed::Box, println, vec, vec::Vec};

use fictionet_core::layer::Takes;
use fictionet_interface_packets::{IpInput, LinkCast, ToIp};
use fictionet_layer_ip::{Cidr4, Cidr6, Config as IpConfig, NO_CIDR4, NO_CIDR6, Route4};
use fictionet_layer_link::Medium as LinkMedium;

use crate::time::Duration;
use crate::{HostStack, IFACE_MAX_ADDR_COUNT, IFACE_MAX_ROUTE_COUNT, Routing, address_count};

/// A small seeded generator (splitmix64), local to each run.
pub struct Draw(pub u64);

impl Draw {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    pub fn pick<T: Copy>(&mut self, from: &[T]) -> T {
        from[self.below(from.len())]
    }
    pub fn bit(&mut self) -> bool {
        self.next() & 1 == 1
    }
}

/// One call's arguments to `Stack::configure`.
#[derive(Clone)]
pub struct Call {
    pub addrs4: [Cidr4; IFACE_MAX_ADDR_COUNT],
    pub addrs4_len: usize,
    pub addrs6: [Cidr6; IFACE_MAX_ADDR_COUNT],
    pub addrs6_len: usize,
    pub routing: Routing,
}

/// A step of a run, kept so a second stack can take the same ones.
#[derive(Clone)]
pub enum Step {
    Clock(u64),
    AnyIp(bool),
    Loopback(bool),
    Reassembly(u64),
    Arrive(Vec<u8>),
    Configure(Box<Call>),
}

/// How a run's stack is made.
#[derive(Clone, Copy)]
pub struct Making {
    pub medium: LinkMedium,
    pub mtu: usize,
}

/// A making drawn: IP or Ethernet medium, one of a few MTUs.
pub fn draw_making(draw: &mut Draw) -> Making {
    Making {
        medium: if draw.bit() {
            LinkMedium::Ip
        } else {
            LinkMedium::Ethernet
        },
        mtu: draw.pick(&[1500, 1280, 576]),
    }
}

pub fn make(m: Making) -> HostStack {
    let address = match m.medium {
        LinkMedium::Ip => [0; 6],
        LinkMedium::Ethernet => [2, 0, 0, 0, 0, 1],
    };
    HostStack::new(
        crate::host_arenas(),
        crate::ip_arenas(1500, 16),
        m.medium,
        address,
        m.mtu,
        fictionet_layer_link::Sources {
            nd: fictionet_core::NdSource::new([1; 32]),
            dad: fictionet_core::DadSource::new([2; 32]),
        },
        fictionet_core::Ipv4IdKey::new([3; 32]),
        0,
    )
    .expect("a stack")
}

pub fn take(stack: &mut HostStack, step: &Step) {
    match step {
        Step::Clock(t) => {
            let _ = stack.advance_clock(*t);
        }
        Step::AnyIp(on) => stack.set_any_ip(*on),
        Step::Loopback(on) => stack.set_loopback(*on),
        Step::Reassembly(ms) => {
            let _ = stack.set_reassembly_timeout(Duration::from_millis(*ms));
        }
        Step::Arrive(bytes) => {
            let now = stack.last_now;
            let _ = stack.ip.arrive(
                now,
                ToIp::Packet(IpInput::Ipv4 {
                    bytes,
                    link: LinkCast::Unicast,
                }),
            );
        }
        Step::Configure(c) => {
            let _ = stack.configure(&c.addrs4, c.addrs4_len, &c.addrs6, c.addrs6_len, &c.routing);
        }
    }
}

/// A second stack made as `making` says that has taken `steps`.
pub fn replayed(making: Making, steps: &[Step]) -> HostStack {
    let mut replay = make(making);
    for step in steps {
        take(&mut replay, step);
    }
    replay
}

/// What `host_view` reads: IP's configuration, addresses, static routes,
/// the held Redirect (set, source, destination, TOS, gateway) and the
/// stack's clock.
pub type HostView = (
    IpConfig,
    Vec<Cidr4>,
    Vec<Route4>,
    (bool, u32, u32, u8, u32),
    u64,
);

/// What two stacks' IP hosts hold that the steps before a call can change
/// and the steps of `configure` up to the gateway read.
pub fn host_view(stack: &HostStack) -> HostView {
    let h = &stack.ip.host;
    (
        h.config,
        h.v4.as_ref()[..h.v4_len].to_vec(),
        h.routes4.as_ref()[..h.routes4_len].to_vec(),
        (
            h.redirect4_set,
            h.redirect4_src,
            h.redirect4_dst,
            h.redirect4_tos,
            h.redirect4_gw,
        ),
        stack.last_now,
    )
}

/// The steps `configure` runs on IP before `set_gateway4`, on `stack`,
/// calling the functions `configure` calls; returns IP's configuration
/// right after `install_routes` and `Ip::configured`.
fn config_before_gateway(stack: &mut HostStack, c: &Call) -> IpConfig {
    let now = stack.last_now;
    let len4 = address_count(c.addrs4_len);
    let host = &mut stack.ip.host;
    host.set_now(now);
    let _redirect = host.take_redirect4(now);
    host.v4_len = 0;
    let mut i = 0;
    while i < len4 {
        let _ = host.add4(c.addrs4[i]);
        i += 1;
    }
    crate::install_routes(host, now, &c.routing);
    stack.ip.configured();
    stack.ip.host.config
}

const FIELDS: [&str; 9] = [
    "gateway4",
    "gateway6",
    "hop_limit",
    "mtu",
    "path_mtu_expiry_ms",
    "reassembly_timeout_ms",
    "any_ip",
    "loopback",
    "ipv4_id_key",
];

/// Which fields of `a` and `b` differ, by name; every field is named.
fn differing(a: &IpConfig, b: &IpConfig) -> [bool; 9] {
    let IpConfig {
        gateway4,
        gateway6,
        hop_limit,
        mtu,
        path_mtu_expiry_ms,
        reassembly_timeout_ms,
        any_ip,
        loopback,
        ipv4_id_key,
    } = *a;
    [
        gateway4 != b.gateway4,
        gateway6 != b.gateway6,
        hop_limit != b.hop_limit,
        mtu != b.mtu,
        path_mtu_expiry_ms != b.path_mtu_expiry_ms,
        reassembly_timeout_ms != b.reassembly_timeout_ms,
        any_ip != b.any_ip,
        loopback != b.loopback,
        ipv4_id_key != b.ipv4_id_key,
    ]
}

fn internet(bytes: &[u8]) -> u16 {
    let mut sum = 0u32;
    for pair in bytes.chunks(2) {
        let word = u32::from(pair[0]) << 8 | u32::from(*pair.get(1).unwrap_or(&0));
        sum += word;
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

fn v4(protocol: u8, source: u32, destination: u32, tos: u8, payload: &[u8]) -> Vec<u8> {
    let mut p = vec![0u8; 20 + payload.len()];
    p[0] = 0x45;
    p[1] = tos;
    p[2..4].copy_from_slice(&((20 + payload.len()) as u16).to_be_bytes());
    p[8] = 64;
    p[9] = protocol;
    p[12..16].copy_from_slice(&source.to_be_bytes());
    p[16..20].copy_from_slice(&destination.to_be_bytes());
    let sum = internet(&p[..20]);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    p[20..].copy_from_slice(payload);
    p
}

/// An ICMP Redirect (host, code 1) from `by` to `to_host` about a datagram
/// from `from` to `to` with TOS `tos`, naming `named`.
pub fn redirect(by: u32, to_host: u32, from: u32, to: u32, tos: u8, named: u32) -> Vec<u8> {
    let mut m = vec![5, 1, 0, 0];
    m.extend(named.to_be_bytes());
    m.extend(v4(17, from, to, tos, &[0; 8]));
    let sum = internet(&m);
    m[2..4].copy_from_slice(&sum.to_be_bytes());
    v4(1, by, to_host, 0, &m)
}

fn mask(prefix: u8) -> u32 {
    if prefix == 0 {
        0
    } else {
        u32::MAX << (32 - u32::from(prefix))
    }
}

/// An address on the network of `c`, other than its own.
pub fn neighbour(d: &mut Draw, c: Cidr4) -> u32 {
    let m = mask(c.prefix);
    let host = (d.next() as u32) & !m;
    let a = (c.address & m) | host;
    if a == c.address { c.address ^ 1 } else { a }
}

const BASES: [u32; 5] = [
    0x0a00_0001, // 10.0.0.1
    0x0a00_0201, // 10.0.2.1
    0xc0a8_0105, // 192.168.1.5
    0xac10_0a0a, // 172.16.10.10
    0xc633_6405, // 198.51.100.5
];
pub const FAR: [u32; 4] = [0xcb00_7109, 0x0808_0808, 0x6440_0001, 0xc000_0201];

/// The IPv4 addresses of a call and how many there are.
fn draw_addresses(d: &mut Draw, held: &[Cidr4]) -> ([Cidr4; IFACE_MAX_ADDR_COUNT], usize) {
    let mut addrs4 = [NO_CIDR4; IFACE_MAX_ADDR_COUNT];
    // Keep the held addresses sometimes, so a call repeats them.
    let n = if !held.is_empty() && d.below(4) == 0 {
        let n = held.len().min(IFACE_MAX_ADDR_COUNT);
        addrs4[..n].copy_from_slice(&held[..n]);
        n
    } else {
        let n = 1 + d.below(2);
        for slot in addrs4.iter_mut().take(n) {
            let address = match d.below(4) {
                0 => d.next() as u32,
                _ => d.pick(&BASES) ^ ((d.below(4) as u32) << d.below(3)),
            };
            *slot = Cidr4 {
                address,
                prefix: 8 + d.below(25) as u8,
            };
        }
        n
    };
    (addrs4, n)
}

/// The IPv4 gateway, IPv6 default router and static routes of a call,
/// around the call's first address `first` and one of its own, `own`.
fn draw_routing(d: &mut Draw, first: Cidr4, own: u32) -> Routing {
    let gateway4 = match d.below(9) {
        0 | 1 => 0,
        2 => own,
        3 | 4 => neighbour(d, first),
        5 => d.pick(&FAR),
        6 => (first.address & mask(first.prefix)) | !mask(first.prefix),
        7 => u32::MAX,
        _ => d.next() as u32,
    };
    let mut routing = Routing::NONE;
    routing.gateway4 = gateway4;
    routing.gateway6 = match d.below(4) {
        0 => 0xfe80_0000_0000_0000_0000_0000_0000_0001,
        1 => 0x2001_0db8_0000_0000_0000_0000_0000_0001,
        _ => 0,
    };
    let routes = d.below(IFACE_MAX_ROUTE_COUNT.min(4) + 1);
    for r in routing.routes4.iter_mut().take(routes) {
        let prefix_len = d.pick(&[0u8, 8, 16, 24, 32, 12]);
        let prefix = match d.below(3) {
            0 => d.pick(&FAR),
            1 => 0x0a09_0000,
            _ => d.next() as u32,
        } & mask(prefix_len);
        let gateway = match d.below(5) {
            0 => own,
            1 => neighbour(d, first),
            2 => d.pick(&FAR),
            3 => 0,
            _ => d.next() as u32,
        };
        let expires_at = d.pick(&[u64::MAX, u64::MAX, 500, 5_000, 50_000]);
        *r = Route4 {
            prefix,
            prefix_len,
            gateway,
            expires_at,
        };
    }
    routing.routes4_len = routes;
    routing
}

pub fn draw_call(d: &mut Draw, held: &[Cidr4]) -> Call {
    let (addrs4, n) = draw_addresses(d, held);
    let first = addrs4[0];
    let own = addrs4[d.below(n)].address;
    let routing = draw_routing(d, first, own);
    let mut addrs6 = [NO_CIDR6; IFACE_MAX_ADDR_COUNT];
    let addrs6_len = if d.below(4) == 0 {
        addrs6[0] = Cidr6 {
            address: 0xfe80_0000_0000_0000_0000_0000_0000_0002,
            prefix: 64,
        };
        1
    } else {
        0
    };
    Call {
        addrs4,
        addrs4_len: n,
        addrs6,
        addrs6_len,
        routing,
    }
}

#[derive(Default)]
struct Counts {
    calls: u64,
    refused: u64,
    configured_equal: u64,
    configured_differs: u64,
    field_differs: [u64; 9],
    end_gateway4_equal: u64,
    end_gateway4_differs: u64,
    replay_mismatch: u64,
    redirect_held: u64,
    redirect_learned: u64,
    any_ip_on: u64,
    loopback_on: u64,
    two_addresses: u64,
    with_routes: u64,
    repeated: u64,
    gateway_zero: u64,
    gateway_own: u64,
    by_prefix: BTreeMap<u8, u64>,
    ethernet: u64,
}

/// A step drawn on `stack`, or none when the step drawn is a Redirect the
/// host has no path for. `now` is the clock the steps have moved to.
fn draw_step(draw: &mut Draw, stack: &HostStack, now: &mut u64) -> Option<Step> {
    let step = match draw.below(10) {
        0 => {
            *now += draw.pick(&[1u64, 100, 1000, 10_000]);
            Step::Clock(*now)
        }
        1 => Step::AnyIp(draw.bit()),
        2 => Step::Loopback(draw.bit()),
        3 => Step::Reassembly(draw.pick(&[1u64, 30_000, 60_000, 120_000, 0])),
        4 => {
            // A Redirect from the first hop of a path the host has.
            let host = &stack.ip.host;
            if host.v4_len == 0 {
                return None;
            }
            let me = host.v4.as_ref()[draw.below(host.v4_len)];
            let dst = draw.pick(&FAR);
            let tos = draw.pick(&[0u8, 0x10]);
            let router = host.next_hop4_for_at(me.address, dst, tos, stack.last_now)?;
            let named = neighbour(draw, me);
            Step::Arrive(redirect(router, me.address, me.address, dst, tos, named))
        }
        _ => {
            let host = &stack.ip.host;
            let held = host.v4.as_ref()[..host.v4_len].to_vec();
            Step::Configure(Box::new(draw_call(draw, &held)))
        }
    };
    Some(step)
}

/// Counts the shape of an accepted call: its addresses, routes and
/// gateway, whether the stack took a call before, the medium.
fn count_call_shape(counts: &mut Counts, call: &Call, making: Making, calls_here: u64) {
    if call.addrs4_len == 2 {
        counts.two_addresses += 1;
    }
    if call.routing.routes4_len > 0 {
        counts.with_routes += 1;
    }
    if calls_here > 0 {
        counts.repeated += 1;
    }
    if call.routing.gateway4 == 0 {
        counts.gateway_zero += 1;
    }
    if call.addrs4[..call.addrs4_len]
        .iter()
        .any(|address| address.address == call.routing.gateway4)
    {
        counts.gateway_own += 1;
    }
    for address in &call.addrs4[..call.addrs4_len] {
        *counts.by_prefix.entry(address.prefix).or_default() += 1;
    }
    if matches!(making.medium, LinkMedium::Ethernet) {
        counts.ethernet += 1;
    }
}

/// Counts whether the configuration right after `install_routes` and
/// `Ip::configured` equals `before`, and which fields differ.
fn count_config(counts: &mut Counts, after_configured: &IpConfig, before: &IpConfig) {
    if after_configured == before {
        counts.configured_equal += 1;
    } else {
        counts.configured_differs += 1;
        let diff = differing(after_configured, before);
        for (field, differs) in diff.iter().enumerate() {
            if *differs {
                counts.field_differs[field] += 1;
            }
        }
    }
}

/// Runs `call` on `stack` and on a replay of `steps`, and counts.
fn check_call(
    counts: &mut Counts,
    stack: &mut HostStack,
    making: Making,
    steps: &[Step],
    call: &Call,
    calls_here: &mut u64,
) {
    // The replayed stack: the same making, the same steps.
    let mut replay = replayed(making, steps);
    if host_view(&replay) != host_view(stack) {
        counts.replay_mismatch += 1;
    }
    let before = stack.ip.host.config;
    let held_redirect = stack.ip.host.redirect4_set;
    let after_configured = config_before_gateway(&mut replay, call);
    let ok = stack.configure(
        &call.addrs4,
        call.addrs4_len,
        &call.addrs6,
        call.addrs6_len,
        &call.routing,
    );
    counts.calls += 1;
    if ok {
        count_config(counts, &after_configured, &before);
        if stack.ip.host.config.gateway4 == call.routing.gateway4 {
            counts.end_gateway4_equal += 1;
        } else {
            counts.end_gateway4_differs += 1;
        }
        if held_redirect {
            counts.redirect_held += 1;
        }
        if before.any_ip {
            counts.any_ip_on += 1;
        }
        if before.loopback {
            counts.loopback_on += 1;
        }
        count_call_shape(counts, call, making, *calls_here);
        *calls_here += 1;
    } else {
        counts.refused += 1;
    }
}

/// Prints the counts.
fn report(counts: &Counts, seeds: u64) {
    let accepted = counts.calls - counts.refused;
    println!(
        "seeds {seeds}, configure calls {} (refused {}, accepted {accepted})",
        counts.calls, counts.refused
    );
    println!(
        "config after install_routes + configured equals config before: {} of {accepted}; differs {}",
        counts.configured_equal, counts.configured_differs
    );
    for (field, name) in FIELDS.iter().enumerate() {
        println!("  differs in {name}: {}", counts.field_differs[field]);
    }
    println!(
        "end state config.gateway4 == routing.gateway4: {} of {accepted}; differs {}",
        counts.end_gateway4_equal, counts.end_gateway4_differs
    );
    println!(
        "replayed stack differs from the run before a call: {}",
        counts.replay_mismatch
    );
    println!(
        "accepted calls with: Redirect held {}, any_ip on {}, loopback on {}, 2 addresses {}, static routes {}, repeated on the same stack {}, gateway 0 {}, gateway own address {}, Ethernet {}",
        counts.redirect_held,
        counts.any_ip_on,
        counts.loopback_on,
        counts.two_addresses,
        counts.with_routes,
        counts.repeated,
        counts.gateway_zero,
        counts.gateway_own,
        counts.ethernet
    );
    println!("Redirects learned (steps): {}", counts.redirect_learned);
    println!("addresses by prefix: {:?}", counts.by_prefix);
}

/// Over many seeds, at every `Stack::configure` call of the run: IP's
/// configuration right after `install_routes` and `Ip::configured` equals
/// the one before the call; and the IPv4 gateway after the call is the
/// one it names. Prints the counts; fails on any difference.
#[test]
fn configure_config_before_gateway_is_unchanged() {
    let seeds: u64 = 3_000;
    let mut counts = Counts::default();
    for seed in 0..seeds {
        let mut draw = Draw(seed);
        let making = draw_making(&mut draw);
        let mut stack = make(making);
        let mut steps: Vec<Step> = Vec::new();
        let mut now = 0u64;
        let mut calls_here = 0u64;
        let length = 4 + draw.below(20);
        for _ in 0..length {
            let Some(step) = draw_step(&mut draw, &stack, &mut now) else {
                continue;
            };
            if let Step::Configure(call) = &step {
                check_call(
                    &mut counts,
                    &mut stack,
                    making,
                    &steps,
                    call,
                    &mut calls_here,
                );
            } else {
                take(&mut stack, &step);
                if matches!(step, Step::Arrive(_)) && stack.ip.host.redirect4_set {
                    counts.redirect_learned += 1;
                }
            }
            steps.push(step);
        }
    }
    report(&counts, seeds);
    assert_eq!(
        counts.replay_mismatch, 0,
        "the replayed stack is not the run's"
    );
    assert_eq!(
        counts.configured_differs, 0,
        "configure changed IP's config before the gateway"
    );
}
