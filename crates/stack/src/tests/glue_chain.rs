//! The stack's hand-written glue against core's generic join over the
//! same layers.
//!
//! Each node `a` is two copies of the same interface given the same
//! inputs: `glue`, a [`Stack`] under a [`SocketSet`], driven through
//! the entrances `fictionet-net` calls, in the order it calls them; and
//! `join`, the same link, IP, TCP and UDP held in core's
//! `Chain<Chain<Link, Ip>, Pair<Tcp, Udp>>` (the nesting of the
//! whole-stack theorem) and driven only through the join's own calls
//! (`Takes::arrive`, `Holds::release` after `Held`, `Takes::pull`,
//! `Layer::prepare`, `Layer::emit`, `Layer::wake`) and the transports' API:
//!
//! * a frame: the glue's `deliver_frame`, `deliver_frame_eth` or
//!   `deliver_frame_ip`, then its `pull`, as `net` pulls after its
//!   frames; the join's `arrive`, then `pull` until it answers `Nothing`;
//! * maintenance: the glue's `poll_maintenance_now`; the join's `pull`
//!   until `Nothing`;
//! * egress: the glue's steps as `net`'s egress loop takes them (the
//!   link's own, IP's own, then the transport whose turn it is; after a
//!   transport's `Retry` only the link's and IP's own, then the end); the
//!   join's `prepare` then `emit` on a buffer of the length `prepare`
//!   answered, until `prepare` answers `None`;
//! * the deadline: the glue's `lower_wake` with the transports' wakes;
//!   the join's `wake`.
//!
//! Records the join's `pull` hands up past the transports go to the user,
//! who keeps none; the set's pull takes the same records for its sockets.
//!
//! The glue's clock call (`advance_clock`) moves only the stack's own
//! clock and has no join call: the layers' clocks move when they are
//! called, on both copies.
//!
//! After every call both copies must write the same octets and give the
//! same answer to every read of layer state. Each seed runs until the
//! first difference, which is reported.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

extern crate std;

use crate::tests::egress;
use crate::tests::harness::{Datagrams, Streams, Up, fold, mac, sources, stack_at, v4, v6};
use crate::tests::worlds::{
    Copies, Counts, Reads, Shape, UDP_PORT, World, addresses, complete_short_eth, destinations,
    frame_kind, ipv4_header, routing, tcp, transport_reads, udp,
};
use core::time::Duration;
use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Chain, Holds, Layer, Pair, Pulled, Takes};
use fictionet_interface_datagrams_with_ports::{SendRequest, ToUdp};
use fictionet_interface_frames::Wire;
use fictionet_interface_packets::{Address4Request, AddressRequest};
use fictionet_interface_streams::tcp::{TcpBound, TcpHostCall};
use fictionet_layer_ip::{Cidr4, Cidr6, Config as IpConfig, Ip, OwnedIp};
use fictionet_layer_link::{Config as LinkConfig, Link, Medium as LinkMedium, OwnedLink};
use fictionet_layer_tcp::Tcp;
use fictionet_layer_udp::{Addresses, Udp};
use fictionet_stack::{HostStack, Routing};
use std::alloc::Global;
use std::boxed::Box;
use std::format;
use std::println;
use std::string::String;
use std::string::ToString;
use std::{vec, vec::Vec};

// ---------------------------------------------------------------------
// The layers called one at a time.

type IpLayer = Ip<OwnedIp<Global>>;
type Lower = Chain<Link<OwnedLink<Global>>, IpLayer>;
type Join = Chain<Lower, Pair<Tcp<Streams>, Udp<Datagrams>>>;

/// `Stack::configure`'s calls on the join's link and IP: IP's `add4`, the
/// link's `address4`, `set_ipv4_broadcasts` and `request`, IP's routes,
/// `configured` and `configure6`.
fn configure_layers(
    link: &mut Link<OwnedLink<Global>>,
    ip: &mut IpLayer,
    now: u64,
    addrs4: &[Cidr4],
    addrs6: &[Cidr6],
    routing: &Routing,
) -> bool {
    if !IpLayer::addrs_valid(addrs4, addrs6) {
        return false;
    }
    let redirect = ip.host.take_redirect4(now);
    ip.host.v4_len = 0;
    while link.addresses_len > 0 {
        let held = link.addresses[0];
        link.address4(Address4Request::Withdraw(held));
    }
    let mut broadcasts = Vec::new();
    for cidr in addrs4 {
        let added = ip.host.add4(*cidr);
        if added && cidr.prefix < 31 && broadcasts.len() < LinkConfig::DEFAULT.addresses {
            broadcasts.push(cidr.address | !fictionet_layer_ip::mask4(cidr.prefix));
        }
        link.address4(Address4Request::Install(cidr.address));
    }
    link.set_ipv4_broadcasts(&broadcasts);
    let mut at = 0;
    while at < link.nd.own_len {
        let held = link.nd.own[at].address;
        if addrs6.iter().any(|c| c.address == held) {
            at += 1;
        } else {
            link.request(now, AddressRequest::Withdraw(held));
        }
    }
    for cidr in addrs6 {
        if link.nd.own_place(cidr.address) == link.nd.own_len {
            link.request(
                now,
                AddressRequest::Install {
                    address: cidr.address,
                    anycast: false,
                    preferred_lifetime: None,
                    valid_lifetime: None,
                },
            );
        }
    }
    ip.host.clear_routes4();
    for r in &routing.routes4[..routing.routes4_len.min(routing.routes4.len())] {
        let _ = ip.host.add_route4(now, *r);
    }
    ip.host.clear_routes6();
    for r in &routing.routes6[..routing.routes6_len.min(routing.routes6.len())] {
        let _ = ip.host.add_route6(now, *r);
    }
    ip.configured();
    ip.set_gateway4(now, routing.gateway4, redirect);
    ip.configure6(now, addrs6, routing.gateway6);
    true
}

/// The link and IP as `Stack::new` builds them (`Link::new`, `Ip::new`,
/// the link's clock, one `configure` with no address).
fn join_lower(
    medium: LinkMedium,
    address: [u8; 6],
    mtu: usize,
    sources: fictionet_layer_link::Sources,
    now: u64,
) -> (Link<OwnedLink<Global>>, IpLayer) {
    let mut link = Link::new(
        &LinkConfig::DEFAULT,
        crate::host_arenas(),
        medium,
        address,
        sources,
        mtu as u32,
    )
    .unwrap();
    let limits = crate::ip_limits(crate::reassembly_arena(1500), 16);
    let arenas = crate::ip_arenas(1500, 16);
    let mut config = IpConfig::new(mtu);
    config.ipv4_id_key = [3; 32];
    let mut ip = Ip::new(config, &limits, arenas).unwrap();
    link.advance(now);
    assert!(configure_layers(
        &mut link,
        &mut ip,
        now,
        &[],
        &[],
        &Routing::NONE
    ));
    (link, ip)
}

// ---------------------------------------------------------------------
// What `net` reads, from either copy.

/// The reads of layer state only: the glue's own fields (its clock, its
/// configuration copies, its link failure flag) have no join part.
fn layer_only(mut r: Reads) -> Reads {
    r.last_now = 0;
    r.config_gen = 0;
    r.sources = (0, 0);
    r.addresses = Addresses::NONE;
    r.sizes = (0, 0);
    r.next_poll_ms = None;
    r
}

fn glue_reads(s: &HostStack, up: &Up, raw: u64) -> Reads {
    let mut r = Reads {
        last_now: 0,
        config_gen: 0,
        sources: (0, 0),
        addresses: Addresses::NONE,
        sizes: (0, 0),
        tcp_first: false,
        payload_max: s.ip.host.payload_max,
        path_mtu: destinations().iter().map(|d| s.path_mtu(d)).collect(),
        reassembly_timeout: s.reassembly_timeout(),
        any_ip: s.any_ip(),
        receive_limit: s.receive_limit(),
        link_owed: s.link.owed_len > 0,
        needs_link_drain: s.needs_link_drain(),
        needs_ip_drain: s.needs_ip_drain(),
        lower_wake: s.lower_wake(),
        next_poll_ms: None,
        has_group4: s.has_group4(0xe000_0001),
        udp_max_sizes: destinations()
            .iter()
            .map(|d| s.udp_max_sizes(Address::v4(v4(1)), *d, 0))
            .collect(),
        tcp_wake: 0,
        udp_wake: 0,
        tcp: Vec::new(),
        tcp_readable: Vec::new(),
        udp_rx: 0,
        udp_tx: Vec::new(),
        udp_send_error: String::new(),
        udp_chosen: 0,
        udp_deferred_at: 0,
    };
    let _ = raw;
    transport_reads(&up.tcp.host, &up.udp.udp, &mut r);
    r
}

fn join_path_mtu(ip: &IpLayer, now: u64, destination: &Address) -> u32 {
    let _ = now;
    match destination {
        Address::V4(d) => {
            ip.host.payload_max4(u32::from_be_bytes(*d)) + fictionet_layer_ip::HEADER4 as u32
        }
        Address::V6(d) => {
            ip.host.payload_max6(u128::from_be_bytes(*d)) + fictionet_layer_ip::HEADER6 as u32
        }
    }
}

fn join_lower_wake(link: &Link<OwnedLink<Global>>, ip: &IpLayer) -> u64 {
    Layer::wake(link).min(Layer::wake(ip))
}

fn join_reads(j: &Join, now: u64) -> Reads {
    let link = &j.lower.lower;
    let ip = &j.lower.upper;
    let host = &ip.host;
    let link_due = link.due.min(link.arp_due);
    let mut r = Reads {
        last_now: 0,
        config_gen: 0,
        sources: (0, 0),
        addresses: Addresses::NONE,
        sizes: (0, 0),
        tcp_first: false,
        payload_max: host.payload_max,
        path_mtu: destinations()
            .iter()
            .map(|d| join_path_mtu(ip, now, d))
            .collect(),
        reassembly_timeout: Duration::from_millis(ip.reassembly_timeout_ms()),
        any_ip: ip.any_ip(),
        receive_limit: link.receive_limit(),
        link_owed: link.owed_len > 0,
        needs_link_drain: (link.owed_len > 0) | (now >= link_due),
        needs_ip_drain: ((host.reports.len | host.icmp.len) != 0)
            | (ip.reasm.wake() <= now)
            | (host.want_wake <= now)
            | ((host.routes4_len | host.routes6_len) != 0),
        lower_wake: join_lower_wake(link, ip),
        next_poll_ms: None,
        has_group4: host.has_group4(0xe000_0001),
        udp_max_sizes: destinations()
            .iter()
            .map(|d| match d {
                Address::V4(b) => {
                    let (a, s) = ip.max_sizes4(now, (v4(1), u32::from_be_bytes(*b), 0));
                    (a as usize, s as usize)
                }
                Address::V6(b) => {
                    let (a, s) = ip.max_sizes6(u128::from_be_bytes(*b));
                    (a as usize, s as usize)
                }
            })
            .collect(),
        tcp_wake: 0,
        udp_wake: 0,
        tcp: Vec::new(),
        tcp_readable: Vec::new(),
        udp_rx: 0,
        udp_tx: Vec::new(),
        udp_send_error: String::new(),
        udp_chosen: 0,
        udp_deferred_at: 0,
    };
    transport_reads(&j.upper.first, &j.upper.second, &mut r);
    r
}

/// The lines of two pretty-printed values that differ.
fn diff_lines(a: &str, b: &str) -> String {
    let mut out = String::new();
    for (x, y) in a.lines().zip(b.lines()) {
        if x != y {
            out.push_str(&format!("\n    glue: {}\n    join: {}", x.trim(), y.trim()));
        }
    }
    if a.lines().count() != b.lines().count() {
        out.push_str("\n    (different line counts)");
    }
    out
}

struct Twin {
    glue: HostStack,
    glue_up: Up,
    join: Join,
    jnow: u64,
    ethernet: bool,
    raw: u64,
    counts: Counts,
    tag: String,
}

impl Copies for Twin {
    fn new(shape: Shape, start: u64, tag: String) -> Self {
        let (medium, mtu, last) = (shape.medium, shape.mtu, 1);
        let mut glue = stack_at(medium, last, mtu, start);
        let (mut link, mut ip) = join_lower(medium, mac(last), mtu, sources(last), start);
        let (a4, a6, n6) = addresses(last, shape.ipv6);
        assert!(glue.configure(&a4, 1, &a6, n6, &routing()));
        assert!(configure_layers(
            &mut link,
            &mut ip,
            start,
            &a4[..1],
            &a6[..n6],
            &routing()
        ));
        let jnow = start;
        let mut join_tcp = tcp(last);
        join_tcp.set_device_mtu(mtu as u32);
        let mut join_udp = udp(last);
        egress::bind(&mut join_udp, UDP_PORT);
        let join = Chain::new(
            Chain::new(link, ip),
            Pair::new(
                join_tcp,
                fictionet_layer_tcp::PROTOCOL,
                join_udp,
                fictionet_layer_udp::PROTOCOL,
            ),
        );
        let twin = Self {
            glue,
            glue_up: egress::upper(tcp(last), udp(last), mtu as u32, UDP_PORT),
            join,
            jnow,
            ethernet: matches!(medium, LinkMedium::Ethernet),
            raw: start,
            counts: Counts::default(),
            tag,
        };
        twin.same("configure");
        twin
    }

    fn deliver(&mut self, frame: &[u8], entrance: u8) {
        self.counts.frames_in += 1;
        let which = match (entrance % 2, self.ethernet) {
            (0, _) => {
                self.glue.deliver_frame(&mut self.glue_up, frame);
                "deliver_frame"
            }
            (_, true) => {
                if frame.len() >= fictionet_layer_link::MIN_FRAME {
                    self.counts.fast_eth += 1;
                }
                self.glue.deliver_frame_eth(&mut self.glue_up, frame);
                "deliver_frame_eth"
            }
            (_, false) => {
                self.counts.deliver_ip += 1;
                self.glue.deliver_frame_ip(&mut self.glue_up, frame);
                "deliver_frame_ip"
            }
        };
        // What the arrival left owed up, pulled as `net` pulls after its
        // frames.
        let _ = self.glue.pull(&mut self.glue_up);
        if self.ethernet && complete_short_eth(frame) {
            self.counts.short_eth += 1;
        }
        let now = self.jnow;
        let kind = frame_kind(frame, self.ethernet);
        match Takes::arrive(&mut self.join, now, Wire { bytes: frame }) {
            Arrival::Held => Holds::release(&mut self.join, now, None),
            Arrival::Up(_) | Arrival::Done | Arrival::Refused(_) => {}
        }
        self.join_pulls();
        self.count(&format!(
            "{which} of a {} octet frame ({kind}) / arrive+pull*",
            frame.len()
        ));
    }

    /// One poll of `net`'s on the glue, the join's calls on the join.
    fn poll(&mut self, raw: u64) -> Vec<Vec<u8>> {
        self.clock(raw);
        self.maintenance();
        let g = self.glue_egress();
        let j = self.join_egress();
        if g != j {
            let gk: Vec<String> = g.iter().map(|f| frame_kind(f, self.ethernet)).collect();
            let jk: Vec<String> = j.iter().map(|f| frame_kind(f, self.ethernet)).collect();
            let mut first = String::new();
            for (at, (x, y)) in g.iter().zip(j.iter()).enumerate() {
                if x != y {
                    let mut octets = Vec::new();
                    for (o, (p, q)) in x.iter().zip(y.iter()).enumerate() {
                        if p != q {
                            octets.push(format!("{o}: {p:#04x}/{q:#04x}"));
                        }
                    }
                    first = format!(
                        "first differing frame #{at}: glue {} octets ({}), join {} octets ({}); octets (glue/join) {}",
                        x.len(),
                        gk[at],
                        y.len(),
                        jk[at],
                        octets
                            .iter()
                            .take(12)
                            .cloned()
                            .collect::<Vec<_>>()
                            .join(", ")
                    );
                    break;
                }
            }
            panic!(
                "DIFF frames written by egress: {}\n    glue wrote {:?}\n    join wrote {:?}\n    {first}",
                self.tag, gk, jk
            );
        }
        for f in &g {
            let kind = frame_kind(f, self.ethernet);
            *self
                .counts
                .seen
                .entry(format!("egress {kind}"))
                .or_default() += 1;
            self.counts.frames_out += 1;
            self.counts.octets_out += f.len() as u64;
            self.counts.emits += 1;
        }
        self.count("egress");
        self.same_wake("egress");
        g
    }

    fn tcp(&self) -> &Tcp<Streams> {
        &self.glue_up.tcp.host
    }

    fn api<T: std::fmt::Debug + PartialEq>(
        &mut self,
        call: impl Fn(&mut Tcp<Streams>, &mut Udp<Datagrams>, u64) -> T,
    ) -> T {
        let now = self.glue.last_now();
        assert_eq!(now, self.jnow);
        let a = call(&mut self.glue_up.tcp.host, &mut self.glue_up.udp.udp, now);
        let pair = &mut self.join.upper;
        let b = call(&mut pair.first, &mut pair.second, now);
        if a != b {
            panic!(
                "DIFF API answer: {}\n    glue: {a:?}\n    join: {b:?}",
                self.tag
            );
        }
        self.count("api");
        a
    }
}

impl Twin {
    /// Both copies give the same answer to every read of layer state.
    fn same(&self, call: &str) {
        let g = layer_only(glue_reads(&self.glue, &self.glue_up, self.raw));
        let j = layer_only(join_reads(&self.join, self.jnow));
        if g != j {
            panic!(
                "DIFF reads after {call}: {}{}",
                self.tag,
                diff_lines(&format!("{g:#?}"), &format!("{j:#?}"))
            );
        }
    }

    /// The glue's deadline (`lower_wake` with the transports') and the
    /// join's `wake`.
    fn same_wake(&self, call: &str) {
        let g = self
            .glue
            .lower_wake()
            .min(Layer::wake(&self.glue_up.tcp.host))
            .min(Layer::wake(&self.glue_up.udp.udp));
        let j = Layer::wake(&self.join);
        if g != j {
            panic!(
                "DIFF wake after {call}: {}\n    glue lower_wake+transports: {g}\n    join wake: {j}",
                self.tag
            );
        }
    }

    fn count(&mut self, call: &str) {
        self.counts.calls += 1;
        self.same(call);
    }

    fn clock(&mut self, raw: u64) {
        self.raw = raw;
        let a = self.glue.advance_clock(raw);
        self.jnow = self.jnow.max(raw);
        assert_eq!(a, self.jnow);
        self.count("advance_clock");
    }

    /// The join's `pull` until it answers `Nothing`.
    fn join_pulls(&mut self) {
        let now = self.jnow;
        for _ in 0..256 {
            match Takes::pull(&mut self.join, now) {
                Pulled::Nothing => return,
                Pulled::Up(_) | Pulled::Taken => {}
            }
        }
        panic!("{}: the join's pull never answered Nothing", self.tag);
    }

    fn maintenance(&mut self) {
        self.glue.poll_maintenance_now(&mut self.glue_up);
        self.join_pulls();
        self.count("poll_maintenance_now / pull*");
    }

    /// The glue's egress loop, as `net` runs it.
    fn glue_egress(&mut self) -> Vec<Vec<u8>> {
        egress::egress(&mut self.glue, &mut self.glue_up, 0xa5)
    }

    /// The join's `prepare`, then `emit` on a buffer of the length it
    /// answered, until `prepare` answers `None`.
    fn join_egress(&mut self) -> Vec<Vec<u8>> {
        let now = self.jnow;
        let mut out = Vec::new();
        for _ in 0..512 {
            match Layer::prepare(&mut self.join, now) {
                Some(h) => {
                    let mut frame = vec![0x5a; h.len];
                    Layer::emit(&mut self.join, now, &mut frame);
                    out.push(frame);
                }
                None => return out,
            }
        }
        panic!("{}: the join's prepare never answered None", self.tag);
    }
}

// ---------------------------------------------------------------------
// The worlds the two copies run in.

/// Runs `seeds` worlds of `shape`; each runs until its first difference.
/// Prints every difference found, grouped by its first line.
fn run_case(shape: Shape, first: u64, seeds: u64, steps: usize) -> (u64, Counts) {
    let mut total = Counts::default();
    let mut differ = 0u64;
    let mut kinds: std::collections::BTreeMap<String, (u64, String)> = Default::default();
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    for seed in first..first + seeds {
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut w = World::<Twin>::new(shape, seed);
            w.a.same_wake("configure");
            w.run(steps);
            w.a.counts
        }));
        match result {
            Ok(c) => {
                total.add(&c);
            }
            Err(e) => {
                differ += 1;
                let msg = e
                    .downcast_ref::<String>()
                    .cloned()
                    .or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()))
                    .unwrap_or_default();
                let first = msg.lines().next().unwrap_or("").to_string();
                let key = match first.find(": Shape") {
                    Some(at) => first[..at].to_string(),
                    None => first.clone(),
                };
                let entry = kinds.entry(key).or_insert((0, msg.clone()));
                entry.0 += 1;
            }
        }
    }
    std::panic::set_hook(hook);
    println!(
        "== {shape:?}: seeds {first}..{} x {steps} steps: {differ} differ",
        first + seeds
    );
    for (k, (n, example)) in &kinds {
        println!("-- {n} seeds first differ at: {k}\n   example: {example}\n");
    }
    if differ < seeds {
        println!("   (seeds that ran to the end without a difference: {total:?})");
    }
    (differ, total)
}

const fn shape(
    medium: LinkMedium,
    mtu: usize,
    ipv6: bool,
    drop: u64,
    cut: u64,
    unplug: bool,
) -> Shape {
    Shape {
        medium,
        mtu,
        ipv6,
        drop,
        cut,
        unplug,
    }
}

/// The shapes `driven.rs` runs, with the seeds and steps of each.
const SHAPES: [(Shape, u64, usize); 6] = [
    (shape(LinkMedium::Ip, 1500, true, 5, 3, false), 48, 400),
    (shape(LinkMedium::Ip, 1000, true, 5, 3, false), 12, 200),
    (
        shape(LinkMedium::Ethernet, 1500, true, 5, 10, false),
        48,
        400,
    ),
    (
        shape(LinkMedium::Ethernet, 1500, false, 5, 10, false),
        12,
        200,
    ),
    (shape(LinkMedium::Ethernet, 1500, true, 0, 0, true), 16, 360),
    (shape(LinkMedium::Ip, 1500, true, 0, 0, true), 8, 360),
];

/// Every shape `driven.rs` runs. The test fails when any seed differs.
#[test]
fn glue_against_the_join() {
    let mut differ = 0;
    let mut worlds = 0;
    for (shape, seeds, steps) in SHAPES {
        differ += run_case(shape, 0, seeds, steps).0;
        worlds += seeds;
    }
    println!("== {worlds} worlds, {differ} differ");
    assert_eq!(differ, 0, "seeds where the glue and the join differ");
}

/// The same shapes on seeds none of the runs above uses: twenty times as
/// many, each run twice as long.
#[test]
fn glue_against_the_join_more_seeds() {
    let mut differ = 0;
    let mut worlds = 0;
    for (shape, seeds, steps) in SHAPES {
        differ += run_case(shape, 1000, 20 * seeds, 2 * steps).0;
        worlds += 20 * seeds;
    }
    println!("== {worlds} worlds, {differ} differ");
    assert_eq!(differ, 0, "seeds where the glue and the join differ");
}

// ---------------------------------------------------------------------
// Single cases, each set up to reach one place where the glue does what
// no join call does.

fn quiet(medium: LinkMedium, mtu: usize, ipv6: bool) -> World<Twin> {
    let mut w = World::<Twin>::new(shape(medium, mtu, ipv6, 0, 0, false), 0);
    w.listen_b();
    w.settle(10);
    w
}

fn udp_send(w: &mut World<Twin>, destination: Address, len: usize) {
    let data = vec![0x33; len];
    let _ = w.a.api(move |_tcp, udp, now| {
        let mut scratch = [0u8; 16];
        udp.call(
            now,
            ToUdp::Send(SendRequest {
                src_port: UDP_PORT,
                source: None,
                destination,
                dst_port: UDP_PORT,
                data: &data,
                options: &[],
                ttl: None,
                tos: None,
                dont_fragment: false,
                checksum_off: false,
            }),
            &mut scratch,
        )
        .map(|x| format!("{x:?}"))
    });
}

fn tcp_open(w: &mut World<Twin>, row: usize, remote: u32, port: u16) {
    let _ = w.a.api(move |tcp, _udp, now| {
        tcp.host_call(
            now,
            TcpHostCall::OpenActive {
                row,
                local_address: Address::v4(v4(1)),
                local_port: 40000,
                remote_address: Address::v4(remote),
                remote_port: port,
            },
        )
    });
}

/// An ICMPv4 Fragmentation Needed (RFC 1191) from b about a UDP datagram
/// a sent to b, reporting a next-hop MTU of 576.
fn frag_needed_about_udp(w: &mut World<Twin>) {
    let mut quote = ipv4_header(v4(1), v4(2), 17, 1028, 9, 0x4000);
    quote.extend_from_slice(&UDP_PORT.to_be_bytes());
    quote.extend_from_slice(&UDP_PORT.to_be_bytes());
    quote.extend_from_slice(&[0x04, 0x08, 0, 0]);
    let mut icmp = vec![3, 4, 0, 0, 0, 0];
    icmp.extend_from_slice(&576u16.to_be_bytes());
    icmp.extend_from_slice(&quote);
    let sum = fold(0, &icmp);
    icmp[2..4].copy_from_slice(&sum.to_be_bytes());
    let mut p = ipv4_header(v4(2), v4(1), 1, 20 + icmp.len(), 2, 0);
    p.extend_from_slice(&icmp);
    let f = w.framed(p, [0x08, 0x00]);
    w.a.deliver(&f, 0);
}

/// An ICMPv4 Echo Request from b to a.
fn echo_request(w: &mut World<Twin>) {
    let mut icmp = vec![8, 0, 0, 0, 0, 7, 0, 1, 0x61, 0x62];
    let sum = fold(0, &icmp);
    icmp[2..4].copy_from_slice(&sum.to_be_bytes());
    let mut p = ipv4_header(v4(2), v4(1), 1, 20 + icmp.len(), 1, 0);
    p.extend_from_slice(&icmp);
    let f = w.framed(p, [0x08, 0x00]);
    w.a.deliver(&f, 0);
}

fn case_icmp_too_big_for_udp() {
    let mut w = quiet(LinkMedium::Ip, 1500, false);
    udp_send(&mut w, Address::v4(v4(2)), 1000);
    w.settle(5);
    frag_needed_about_udp(&mut w);
}

fn case_pair_turn() {
    let mut w = quiet(LinkMedium::Ip, 1500, false);
    tcp_open(&mut w, 0, v4(9), 80);
    w.settle(2);
    w.now += 1100;
    udp_send(&mut w, Address::v4(v4(2)), 100);
    w.settle(2);
}

fn case_unblocked_on_ip_done() {
    let mut w = quiet(LinkMedium::Ethernet, 1500, false);
    tcp_open(&mut w, 0, v4(9), 80);
    w.settle(1);
    echo_request(&mut w);
}

fn case_pull_reaches_tcp_reports() {
    let mut w = quiet(LinkMedium::Ip, 1500, false);
    tcp_open(&mut w, 0, v4(2), 81);
    w.settle(5);
    w.now += 10;
    w.settle(2);
    let _ = w.a.api(|tcp, _udp, now| {
        let mut seen = 0u32;
        while let Pulled::Up(_) = Takes::pull(&mut *tcp, now) {
            seen += 1;
        }
        seen
    });
}

fn case_tcp_arrival_mtu() {
    let mut w = quiet(LinkMedium::Ip, 1500, false);
    let _ = w.a.api(|tcp, _udp, now| {
        tcp.host_call(
            now,
            TcpHostCall::OpenPassive {
                row: 0,
                local_port: 80,
                bound: TcpBound::Any,
            },
        )
    });
    let _ = w.b.up.tcp.host.host_call(
        w.now,
        TcpHostCall::OpenActive {
            row: 1,
            local_address: Address::v4(v4(2)),
            local_port: 45000,
            remote_address: Address::v4(v4(1)),
            remote_port: 80,
        },
    );
    w.settle(5);
}

fn case_ipv6_address_sync() {
    let mut w = quiet(LinkMedium::Ethernet, 1500, true);
    for _ in 0..5 {
        w.now += 1000;
        w.settle(5);
    }
    println!(
        "   ipv6_address_sync before the send: glue IP's first IPv6 address {:#x}; join IP's IPv6 address count {}",
        w.a.glue.sources().1,
        w.a.join.lower.upper.host.v6_len
    );
    udp_send(&mut w, Address::v6(v6(2)), 100);
    w.settle(5);
}

fn case_udp_refusal_pulls() {
    let mut w = quiet(LinkMedium::Ip, 1000, true);
    udp_send(&mut w, Address::v6(v6(2)), 100);
    w.settle(2);
}

fn case_udp_resolution_failure() {
    let mut w = quiet(LinkMedium::Ethernet, 1500, true);
    w.now = 2000;
    w.settle(5);
    udp_send(&mut w, Address::v6(v6(9)), 100);
    w.settle(5);
    assert_eq!(w.a.glue_up.udp.udp.rows[0].tx.len, 1);
    for _ in 0..4 {
        w.now += 1000;
        w.settle(5);
    }
    assert_eq!(w.a.glue_up.udp.udp.rows[0].tx.len, 0);
}

/// Two IPv6 neighbors don't answer, and both lookups end in one pull. The
/// datagram that stays lies at the same place in the send queue of both
/// copies, so that the same sends fit after it.
fn case_udp_two_resolution_failures() {
    let mut w = quiet(LinkMedium::Ethernet, 1500, true);
    w.now = 2000;
    w.settle(5);
    // The first one goes, and the one behind it waits past the middle of the
    // ring, so that the third wraps.
    udp_send(&mut w, Address::v4(v4(2)), 946);
    udp_send(&mut w, Address::v6(v6(8)), 6);
    w.settle(5);
    for (destination, len) in [(Address::v6(v6(9)), 500), (Address::v6(v6(8)), 409)] {
        udp_send(&mut w, destination, len);
    }
    w.settle(5);
    w.now += 1000;
    w.settle(5);
    udp_send(&mut w, Address::v4(v4(9)), 404);
    assert_eq!(w.a.glue_up.udp.udp.rows[0].tx.len, 4);
    while w.a.glue_up.udp.udp.rows[0].tx.len == 4 {
        w.now += 100;
        w.settle(5);
    }
    assert_eq!(w.a.glue_up.udp.udp.rows[0].tx.len, 1);
    udp_send(&mut w, Address::v4(v4(9)), 900);
}

/// Each case alone; each must find the glue and the join the same.
#[test]
fn glue_against_the_join_single_cases() {
    let cases: [(&str, fn()); 9] = [
        ("icmp_too_big_for_udp", case_icmp_too_big_for_udp),
        ("pair_turn", case_pair_turn),
        ("unblocked_on_ip_done", case_unblocked_on_ip_done),
        ("pull_reaches_tcp_reports", case_pull_reaches_tcp_reports),
        ("tcp_arrival_mtu", case_tcp_arrival_mtu),
        ("ipv6_address_sync", case_ipv6_address_sync),
        ("udp_refusal_pulls", case_udp_refusal_pulls),
        ("udp_resolution_failure", case_udp_resolution_failure),
        (
            "udp_two_resolution_failures",
            case_udp_two_resolution_failures,
        ),
    ];
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let mut differ = Vec::new();
    for (name, case) in cases {
        match std::panic::catch_unwind(case) {
            Ok(()) => println!("== case {name}: same"),
            Err(e) => {
                let msg = e
                    .downcast_ref::<String>()
                    .cloned()
                    .or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()))
                    .unwrap_or_default();
                println!("== case {name}: {msg}\n");
                differ.push(name);
            }
        }
    }
    std::panic::set_hook(hook);
    assert!(
        differ.is_empty(),
        "cases where the glue and the join differ: {differ:?}"
    );
}
