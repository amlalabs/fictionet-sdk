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
use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Chain, Holds, Layer, Pair, Pulled, Takes};
use fictionet_interface_datagrams_with_ports::{SendRequest, ToUdp};
use fictionet_interface_frames::Wire;
use fictionet_interface_packets::{Address4Request, AddressRequest};
use fictionet_interface_streams::tcp::{TcpBound, TcpHostAnswer, TcpHostCall, TcpName};
use fictionet_layer_ip::{
    ADDRESSES as IP_ADDRESSES, Arenas as IpArenas, Cidr4, Cidr6, Config as IpConfig, FREE, Ip,
    Limits as IpLimits, NO_CIDR4, NO_CIDR6, NO_MESSAGE, NO_PMTU4, NO_PMTU6, NO_ROUTE4, NO_ROUTE6,
    PMTU4_SLOTS, PMTU6_SLOTS, QUEUE, ROUTES as IP_ROUTES, SLOTS,
};
use fictionet_layer_link::{Config as LinkConfig, Link, Medium as LinkMedium, OwnedLink};
use fictionet_layer_tcp::{
    Arenas as TcpArenas, Config as TcpConfig, Conn, EARLY_RUNS, Memory as TcpMemory, NO_RESET,
    Owed as TcpOwed, RESETS, Run, Tcp, runs_for,
};
use fictionet_layer_udp::{
    Addresses, Arenas as UdpArenas, Bootstrap, Config as UdpConfig, HostConfig, MIN_RECEIVE_BUFFER,
    Memory as UdpMemory, Meta, Queue, Socket, SourceCheck, Udp, layout,
};
use fictionet_stack::sockets::{SocketSet, TcpEntry, UdpEntry};
use fictionet_stack::time::Duration;
use fictionet_stack::{
    HostStack, IFACE_MAX_ADDR_COUNT, IpArena, Routing, STANDARD_MESSAGES, STANDARD_REASSEMBLY,
    TcpEthStep, TcpIpStep, UdpEthStep, UdpIpStep,
};
use std::alloc::Global;
use std::boxed::Box;
use std::format;
use std::println;
use std::string::String;
use std::string::ToString;
use std::{vec, vec::Vec};

// Memory of the transports.

struct Streams;
impl crate::sockets::TcpMemory for Streams {
    type Entries = Vec<TcpEntry>;
}
impl crate::sockets::UdpMemory for Datagrams {
    type Entries = Vec<UdpEntry>;
    fn set_addresses(held: &mut Addresses, addresses: Addresses) {
        *held = addresses;
    }
}
impl TcpMemory for Streams {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = [TcpOwed; RESETS];
}

type UdpRow = Socket<Vec<Meta>, Vec<u8>>;
struct Datagrams;
impl UdpMemory for Datagrams {
    type Meta = Vec<Meta>;
    type Payload = Vec<u8>;
    type Rows = Vec<UdpRow>;
    type Addresses = Addresses;
    const BOOTSTRAP: Bootstrap = Bootstrap::Off;
}

type Up = SocketSet<Streams, Datagrams>;

const BUF: usize = 8192;
const ROWS: usize = 2;
const UDP_PORT: u16 = 5000;

const fn v4(last: u8) -> u32 {
    u32::from_be_bytes([10, 0, 0, last])
}

const fn v6(last: u8) -> u128 {
    0xfd00_0000_0000_0000_0000_0000_0000_0000 | last as u128
}

const fn mac(last: u8) -> [u8; 6] {
    [2, 0, 0, 0, 0, last]
}

fn sources(last: u8) -> fictionet_layer_link::Sources {
    fictionet_layer_link::Sources {
        nd: fictionet_core::NdSource::new([last; 32]),
        dad: fictionet_core::DadSource::new([last ^ 0x80; 32]),
    }
}

fn tcp(last: u8) -> Tcp<Streams> {
    let rows = (0..ROWS)
        .map(|_| {
            Conn::closed(
                vec![0; BUF],
                vec![0; BUF],
                vec![Run::EMPTY; EARLY_RUNS],
                vec![Run::EMPTY; runs_for(BUF)],
            )
        })
        .collect();
    let config = TcpConfig {
        connections: ROWS,
        receive_bytes: BUF,
        send_bytes: BUF,
        runs: runs_for(BUF),
        early_runs: EARLY_RUNS,
        resets: RESETS,
    };
    Tcp::new(
        &config,
        TcpArenas {
            rows,
            owed: [NO_RESET; RESETS],
        },
        [last; 32],
    )
    .unwrap()
}

fn udp(last: u8, mtu: usize) -> Udp<Datagrams> {
    let config = UdpConfig {
        sockets: 1,
        entries: 4,
        payload_bytes: MIN_RECEIVE_BUFFER,
    };
    let need = layout(&config);
    let row = Socket {
        port: 0,
        waiting: 0,
        address: None,
        checked4: SourceCheck::Unchecked,
        checked6: SourceCheck::Unchecked,
        remote: None,
        bootstrap: Bootstrap::Off,
        rx: Queue::new(vec![Meta::EMPTY; need.entries], vec![0; need.payload_bytes]),
        tx: Queue::new(vec![Meta::EMPTY; need.entries], vec![0; need.payload_bytes]),
    };
    let host = HostConfig {
        source4: v4(last),
        source6: v6(last),
        size4_max: mtu - fictionet_layer_ip::HEADER4,
        size6_max: mtu.saturating_sub(fictionet_layer_ip::HEADER6),
        ephemeral_key: [last; 32],
    };
    Udp::new(
        &config,
        &host,
        UdpArenas {
            rows: vec![row],
            addresses: Addresses::NONE,
        },
    )
    .unwrap()
}

/// The addresses a node is configured with: `10.0.0.<last>/24` and, when
/// `ipv6`, `fd00::<last>/64`.
fn addresses(
    last: u8,
    ipv6: bool,
) -> (
    [Cidr4; IFACE_MAX_ADDR_COUNT],
    [Cidr6; IFACE_MAX_ADDR_COUNT],
    usize,
) {
    let mut a4 = [NO_CIDR4; IFACE_MAX_ADDR_COUNT];
    a4[0] = Cidr4 {
        address: v4(last),
        prefix: 24,
    };
    let mut a6 = [NO_CIDR6; IFACE_MAX_ADDR_COUNT];
    a6[0] = Cidr6 {
        address: v6(last),
        prefix: 64,
    };
    (a4, a6, usize::from(ipv6))
}

/// The routing a node is configured with: an IPv4 default gateway at
/// `10.0.0.254` (no host answers there) and no static route.
fn routing() -> Routing {
    Routing {
        gateway4: v4(254),
        ..Routing::NONE
    }
}

// ---------------------------------------------------------------------
// The layers called one at a time.

type IpLayer = Ip<IpArena<STANDARD_REASSEMBLY, STANDARD_MESSAGES>>;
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
    let limits = IpLimits::new(crate::arena_data(STANDARD_REASSEMBLY, STANDARD_MESSAGES));
    let arenas = IpArenas {
        addresses4: [NO_CIDR4; IP_ADDRESSES],
        addresses6: [NO_CIDR6; IP_ADDRESSES],
        routes4: [NO_ROUTE4; IP_ROUTES],
        routes6: [NO_ROUTE6; IP_ROUTES],
        slots: [FREE; SLOTS],
        reassembly: [0; STANDARD_REASSEMBLY],
        messages: [NO_MESSAGE; QUEUE],
        message_bytes: [0; STANDARD_MESSAGES],
        path_mtu4: [NO_PMTU4; PMTU4_SLOTS],
        path_mtu6: [NO_PMTU6; PMTU6_SLOTS],
    };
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
// The glue's egress, as `net`'s egress loop takes the stack's steps.

/// One frame of `len` octets written by `write`.
fn frame_of(len: usize, fill: u8, write: impl FnOnce(&mut [u8])) -> Vec<u8> {
    let mut frame = vec![fill; len];
    write(&mut frame);
    frame
}

/// The link's own output, else IP's own (`Stack::prepare_lower`).
fn glue_lower(s: &mut HostStack, fill: u8) -> Option<Vec<u8>> {
    let step = s.prepare_lower()?;
    Some(frame_of(step.frame_len(), fill, |f| s.emit_lower(&step, f)))
}

/// What one transport's step gave.
enum Went {
    Nothing,
    Retry,
    Frame(Vec<u8>),
}

fn tcp_step(s: &mut HostStack, tcp: &mut Tcp<Streams>, ethernet: bool, fill: u8) -> Went {
    if ethernet {
        match s.prepare_tcp_eth(tcp) {
            TcpEthStep::Emit(plan) => Went::Frame(frame_of(plan.frame_len, fill, |f| {
                s.emit_tcp_eth(tcp, &plan, f)
            })),
            TcpEthStep::Retry => Went::Retry,
            TcpEthStep::None => Went::Nothing,
        }
    } else {
        match s.prepare_tcp_ip(tcp) {
            TcpIpStep::Emit(plan) => {
                Went::Frame(frame_of(plan.total, fill, |f| s.emit_tcp_ip(tcp, &plan, f)))
            }
            TcpIpStep::Retry => Went::Retry,
            TcpIpStep::None => Went::Nothing,
        }
    }
}

fn udp_step(s: &mut HostStack, udp: &mut Udp<Datagrams>, ethernet: bool, fill: u8) -> Went {
    if ethernet {
        match s.prepare_udp_eth(udp) {
            UdpEthStep::Emit(plan) => Went::Frame(frame_of(plan.frame_len, fill, |f| {
                s.emit_udp_eth(udp, &plan, f)
            })),
            UdpEthStep::Retry => Went::Retry,
            UdpEthStep::None => Went::Nothing,
        }
    } else {
        match s.prepare_udp_ip(udp) {
            UdpIpStep::Emit(plan) => {
                Went::Frame(frame_of(plan.total, fill, |f| s.emit_udp_ip(udp, &plan, f)))
            }
            UdpIpStep::Retry => Went::Retry,
            UdpIpStep::None => Went::Nothing,
        }
    }
}

/// The glue's egress: the link's and IP's own output first, then the
/// transport whose turn it is, the other when it has nothing; after a
/// transport's `Retry` only the link's and IP's own, then the end.
fn glue_egress(s: &mut HostStack, up: &mut Up, ethernet: bool, fill: u8) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for _ in 0..512 {
        if let Some(f) = glue_lower(s, fill) {
            out.push(f);
            continue;
        }
        let went = if s.tcp_first() {
            match tcp_step(s, &mut up.tcp.host, ethernet, fill) {
                Went::Nothing => udp_step(s, &mut up.udp.udp, ethernet, fill),
                went => went,
            }
        } else {
            match udp_step(s, &mut up.udp.udp, ethernet, fill) {
                Went::Nothing => tcp_step(s, &mut up.tcp.host, ethernet, fill),
                went => went,
            }
        };
        match went {
            Went::Frame(f) => out.push(f),
            Went::Retry => match glue_lower(s, fill) {
                Some(f) => out.push(f),
                None => return out,
            },
            Went::Nothing => return out,
        }
    }
    panic!("the glue's egress never ended");
}

/// `Stack::is_complete_short_eth`: a whole Ethernet II frame shorter than
/// the 60-octet minimum, by its inner length.
fn complete_short_eth(frame: &[u8]) -> bool {
    let len = frame.len();
    if !(fictionet_layer_link::HEADER..fictionet_layer_link::MIN_FRAME).contains(&len) {
        return false;
    }
    let outer = u16::from_be_bytes([frame[12], frame[13]]);
    let (etype, start) = if outer == 0x8100 {
        if len < 18 {
            return false;
        }
        (u16::from_be_bytes([frame[16], frame[17]]), 18)
    } else {
        (outer, 14)
    };
    match etype {
        0x0806 => {
            if len < start + 8 {
                return false;
            }
            let hlen = frame[start + 4] as usize;
            let plen = frame[start + 5] as usize;
            hlen > 0 && plen > 0 && len >= start + 8 + 2 * hlen + 2 * plen
        }
        0x0800 => {
            if len < start + 20 {
                return false;
            }
            let total = u16::from_be_bytes([frame[start + 2], frame[start + 3]]) as usize;
            total >= 20 && len >= start + total
        }
        0x86dd => {
            if len < start + 40 {
                return false;
            }
            let payload = u16::from_be_bytes([frame[start + 4], frame[start + 5]]) as usize;
            (payload > 0 || frame[start + 6] != 0) && len >= start + 40 + payload
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------
// What `net` reads, from either copy.

/// Every read `net` makes of the stack, and the transports' state.
#[derive(Debug, PartialEq, Eq)]
struct Reads {
    last_now: u64,
    config_gen: u64,
    sources: (u32, u128),
    addresses: Addresses,
    sizes: (usize, usize),
    payload_max: (u32, u32),
    path_mtu: Vec<u32>,
    reassembly_timeout: Duration,
    any_ip: bool,
    receive_limit: usize,
    link_owed: bool,
    needs_link_drain: bool,
    needs_ip_drain: bool,
    lower_wake: u64,
    next_poll_ms: Option<u64>,
    has_group4: bool,
    udp_max_sizes: Vec<(usize, usize)>,
    tcp_wake: u64,
    udp_wake: u64,
    tcp: Vec<String>,
    tcp_readable: Vec<usize>,
    udp_rx: usize,
    udp_tx: usize,
    udp_send_error: String,
    udp_chosen: usize,
    udp_deferred_at: u64,
}

fn destinations() -> [Address; 5] {
    [
        Address::v4(v4(2)),
        Address::v4(v4(9)),
        Address::v4(0x0808_0808),
        Address::v6(v6(2)),
        Address::v6(0x2001_0db8 << 96 | 9),
    ]
}

fn transport_reads(tcp: &Tcp<Streams>, udp: &Udp<Datagrams>, r: &mut Reads) {
    r.tcp_wake = Layer::wake(tcp);
    r.udp_wake = Layer::wake(udp);
    for row in 0..ROWS {
        for generation in 0..8 {
            let name = TcpName { row, generation };
            if let Some(status) = tcp.status(name) {
                r.tcp.push(format!("{name:?} {status:?}"));
                let (a, b) = tcp.readable(name);
                r.tcp_readable.push(a.len() + b.len());
            }
        }
    }
    r.udp_rx = udp.rows[0].rx.len;
    r.udp_tx = udp.rows[0].tx.len;
    r.udp_send_error = format!("{:?}", udp.send_error);
    r.udp_chosen = udp.chosen;
    r.udp_deferred_at = udp.deferred_at;
}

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
        udp_tx: 0,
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
        needs_ip_drain: (host.icmp.len > 0)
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
        udp_tx: 0,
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

/// How many calls and frames were compared.
#[derive(Default, Debug)]
struct Counts {
    /// Frames written, by the call that wrote them and the frame's kind.
    seen: std::collections::BTreeMap<String, u64>,
    calls: u64,
    frames_out: u64,
    frames_in: u64,
    octets_out: u64,
    emits: u64,
    fast_eth: u64,
    short_eth: u64,
    deliver_ip: u64,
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

impl Twin {
    fn new(medium: LinkMedium, last: u8, mtu: usize, ipv6: bool, start: u64) -> Self {
        let mut glue = HostStack::new(
            crate::host_arenas(),
            medium,
            mac(last),
            mtu,
            sources(last),
            fictionet_core::Ipv4IdKey::new([3; 32]),
            start,
        )
        .unwrap();
        let (mut link, mut ip) = join_lower(medium, mac(last), mtu, sources(last), start);
        let (a4, a6, n6) = addresses(last, ipv6);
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
        let mut join_udp = udp(last, mtu);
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
            glue_up: egress::upper(tcp(last), udp(last, mtu), mtu as u32, UDP_PORT),
            join,
            jnow,
            ethernet: matches!(medium, LinkMedium::Ethernet),
            raw: start,
            counts: Counts::default(),
            tag: String::new(),
        };
        twin.same("configure");
        twin
    }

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

    /// The glue's egress loop, as `net` runs it.
    fn glue_egress(&mut self) -> Vec<Vec<u8>> {
        glue_egress(&mut self.glue, &mut self.glue_up, self.ethernet, 0xa5)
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

    /// The same API call on both copies' transports, which must answer
    /// the same.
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

/// What a frame carries: ARP, or the IP version and protocol (and the
/// ICMP type).
fn frame_kind(f: &[u8], ethernet: bool) -> String {
    let (etype, ip) = if ethernet {
        if f.len() < 14 {
            return "runt".into();
        }
        (u16::from_be_bytes([f[12], f[13]]), &f[14..])
    } else {
        (0, f)
    };
    if etype == 0x0806 {
        return "arp".into();
    }
    match ip.first().map(|b| b >> 4) {
        Some(4) if ip.len() >= 21 => match ip[9] {
            1 => format!("v4 icmp {}", ip[20]),
            p => format!("v4 {p}"),
        },
        Some(6) if ip.len() >= 41 => match ip[6] {
            58 => format!("v6 icmp {}", ip[40]),
            p => format!("v6 {p}"),
        },
        _ => "other".into(),
    }
}

// ---------------------------------------------------------------------
// The peer and the wire.

/// A plain stack with its transports.
struct Peer {
    stack: HostStack,
    up: Up,
    ethernet: bool,
}

impl Peer {
    fn new(medium: LinkMedium, last: u8, mtu: usize, ipv6: bool, start: u64) -> Self {
        let mut stack = HostStack::new(
            crate::host_arenas(),
            medium,
            mac(last),
            mtu,
            sources(last),
            fictionet_core::Ipv4IdKey::new([3; 32]),
            start,
        )
        .unwrap();
        let (a4, a6, n6) = addresses(last, ipv6);
        assert!(stack.configure(&a4, 1, &a6, n6, &routing()));
        Self {
            stack,
            up: egress::upper(tcp(last), udp(last, mtu), mtu as u32, UDP_PORT),
            ethernet: matches!(medium, LinkMedium::Ethernet),
        }
    }

    fn poll(&mut self, raw: u64) -> Vec<Vec<u8>> {
        self.stack.advance_clock(raw);
        self.stack.poll_maintenance_now(&mut self.up);
        glue_egress(&mut self.stack, &mut self.up, self.ethernet, 0)
    }

    fn deliver(&mut self, frame: &[u8]) {
        self.stack.deliver_frame(&mut self.up, frame);
        let _ = self.stack.pull(&mut self.up);
    }
}

/// A deterministic stream of numbers (splitmix64).
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    fn chance(&mut self, percent: u64) -> bool {
        self.below(100) < percent
    }
}

/// What a case varies.
#[derive(Clone, Copy, Debug)]
struct Shape {
    medium: LinkMedium,
    mtu: usize,
    ipv6: bool,
    /// Percent of frames each way the wire drops.
    drop: u64,
    /// Percent of `a`'s incoming frames cut to their inner length
    /// (Ethernet: a short complete frame) or to a runt.
    cut: u64,
    /// Whether the peer is unplugged for a stretch (address resolution
    /// fails and TCP gives up on the peer).
    unplug: bool,
}

struct World {
    a: Twin,
    b: Peer,
    now: u64,
    rng: Rng,
    shape: Shape,
    unplugged: bool,
    names_a: Vec<TcpName>,
    names_b: [Option<TcpName>; ROWS],
}

/// The ones' complement sum of `bytes` from `sum`, folded (RFC 1071).
fn fold(mut sum: u32, bytes: &[u8]) -> u16 {
    for pair in bytes.chunks(2) {
        sum += u32::from(pair[0]) << 8 | u32::from(*pair.get(1).unwrap_or(&0));
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

fn ipv4_header(
    source: u32,
    destination: u32,
    protocol: u8,
    total: usize,
    id: u16,
    fragment: u16,
) -> Vec<u8> {
    let mut h = vec![0u8; 20];
    h[0] = 0x45;
    h[2..4].copy_from_slice(&(total as u16).to_be_bytes());
    h[4..6].copy_from_slice(&id.to_be_bytes());
    h[6..8].copy_from_slice(&fragment.to_be_bytes());
    h[8] = 64;
    h[9] = protocol;
    h[12..16].copy_from_slice(&source.to_be_bytes());
    h[16..20].copy_from_slice(&destination.to_be_bytes());
    let sum = fold(0, &h);
    h[10..12].copy_from_slice(&sum.to_be_bytes());
    h
}

impl World {
    fn new(shape: Shape, seed: u64) -> Self {
        let start = 1000 + seed * 7;
        let mut a = Twin::new(shape.medium, 1, shape.mtu, shape.ipv6, start);
        a.tag = format!("{shape:?} seed {seed}");
        Self {
            a,
            b: Peer::new(shape.medium, 2, shape.mtu, shape.ipv6, start),
            now: start,
            rng: Rng(seed.wrapping_mul(0x2545_f491_4f6c_dd1d) ^ 0x1234),
            shape,
            unplugged: false,
            names_a: Vec::new(),
            names_b: [None; ROWS],
        }
    }

    /// `frame` as it would come to `a` from `b` with an Ethernet header
    /// when the medium has one.
    fn framed(&self, packet: Vec<u8>, ethertype: [u8; 2]) -> Vec<u8> {
        if self.a.ethernet {
            let mut f = Vec::with_capacity(14 + packet.len());
            f.extend_from_slice(&mac(1));
            f.extend_from_slice(&mac(2));
            f.extend_from_slice(&ethertype);
            f.extend_from_slice(&packet);
            if f.len() < 60 {
                f.resize(60, 0);
            }
            f
        } else {
            packet
        }
    }

    /// What reaches `a`: possibly cut short.
    fn deliver_to_a(&mut self, frame: &[u8]) {
        let mut frame = frame.to_vec();
        if self.rng.chance(self.shape.cut) {
            if self.a.ethernet && frame.len() >= 34 && frame[12..14] == [0x08, 0x00] {
                let inner = u16::from_be_bytes([frame[16], frame[17]]) as usize;
                if self.rng.chance(50) && 14 + inner < frame.len() {
                    frame.truncate(14 + inner);
                } else {
                    frame.truncate(14 + self.rng.below(30) as usize);
                }
            } else if !frame.is_empty() {
                let keep = self.rng.below(frame.len() as u64) as usize;
                frame.truncate(keep);
            }
        }
        let entrance = self.rng.below(2) as u8;
        self.a.deliver(&frame, entrance);
    }

    /// Both nodes polled at the world's clock, their frames carried until
    /// the wire is quiet or `rounds` rounds pass.
    fn settle(&mut self, rounds: usize) {
        for round in 0..rounds {
            let raw_a = if self.rng.chance(10) {
                self.now.saturating_sub(self.rng.below(50))
            } else {
                self.now
            };
            let from_a = self.a.poll(raw_a);
            let from_b = self.b.poll(self.now);
            if from_a.is_empty() && from_b.is_empty() && round > 0 {
                return;
            }
            for f in &from_a {
                if !self.unplugged && !self.rng.chance(self.shape.drop) {
                    self.b.deliver(f);
                }
            }
            let mut from_b = from_b;
            if from_b.len() > 1 && self.rng.chance(10) {
                from_b.swap(0, 1);
            }
            for f in &from_b {
                if !self.unplugged && !self.rng.chance(self.shape.drop) {
                    self.deliver_to_a(f);
                }
            }
        }
    }

    fn established_a(&self) -> Vec<TcpName> {
        self.names_a
            .iter()
            .copied()
            .filter(|n| self.a.glue_up.tcp.host.status(*n).is_some())
            .collect()
    }

    fn random_action(&mut self) {
        let ipv6 = self.shape.ipv6 && self.shape.mtu >= 1280;
        match self.rng.below(18) {
            16 | 17 => {
                // TCP's reports pulled by the user, as `net`'s sockets do.
                let _ = self.a.api(|tcp, _, now| {
                    let mut seen = 0u32;
                    while let Pulled::Up(_) = Takes::pull(&mut *tcp, now) {
                        seen += 1;
                    }
                    seen
                });
            }
            0 | 1 => {
                // An active OPEN from a to b, on either family.
                let row = self.rng.below(ROWS as u64) as usize;
                let six = ipv6 && self.rng.chance(40);
                let (la, ra) = if six {
                    (Address::v6(v6(1)), Address::v6(v6(2)))
                } else {
                    (Address::v4(v4(1)), Address::v4(v4(2)))
                };
                let port = 40000 + self.rng.below(1000) as u16;
                let rp = if self.rng.chance(70) { 80 } else { 81 };
                let answer = self.a.api(move |tcp, _udp, now| {
                    tcp.host_call(
                        now,
                        TcpHostCall::OpenActive {
                            row,
                            local_address: la,
                            local_port: port,
                            remote_address: ra,
                            remote_port: rp,
                        },
                    )
                });
                if let TcpHostAnswer::Named(name) = answer {
                    self.names_a.push(name);
                }
            }
            2 => {
                // An active OPEN to a host that is not there.
                let row = self.rng.below(ROWS as u64) as usize;
                let ra = if self.rng.chance(50) {
                    v4(9)
                } else {
                    0x0808_0808
                };
                let answer = self.a.api(move |tcp, _udp, now| {
                    tcp.host_call(
                        now,
                        TcpHostCall::OpenActive {
                            row,
                            local_address: Address::v4(v4(1)),
                            local_port: 41000,
                            remote_address: Address::v4(ra),
                            remote_port: 80,
                        },
                    )
                });
                if let TcpHostAnswer::Named(name) = answer {
                    self.names_a.push(name);
                }
            }
            3..=5 => {
                // SEND on a connection a holds.
                let names = self.established_a();
                if let Some(&name) = names.get(self.rng.below(names.len().max(1) as u64) as usize) {
                    let len = 1 + self.rng.below(3000) as usize;
                    let fill = self.rng.below(256) as u8;
                    let _ = self.a.api(move |tcp, _udp, now| {
                        let Some((first, _)) = tcp.send_room(name) else {
                            return None;
                        };
                        let n = len.min(first.len());
                        first[..n].fill(fill);
                        if n == 0 {
                            return None;
                        }
                        Some(tcp.host_call(
                            now,
                            TcpHostCall::SendWritten {
                                name,
                                count: n,
                                urgent: false,
                            },
                        ))
                    });
                }
            }
            6 => {
                // RECEIVE on a connection a holds.
                let names = self.established_a();
                if let Some(&name) = names.get(self.rng.below(names.len().max(1) as u64) as usize) {
                    let _ = self.a.api(move |tcp, _udp, now| {
                        let (x, y) = tcp.readable(name);
                        let n = x.len() + y.len();
                        if n == 0 {
                            return None;
                        }
                        Some(tcp.host_call(now, TcpHostCall::ReceiveRead { name, count: n }))
                    });
                }
            }
            7 => {
                // CLOSE or ABORT.
                let names = self.established_a();
                if let Some(&name) = names.get(self.rng.below(names.len().max(1) as u64) as usize) {
                    let abort = self.rng.chance(30);
                    let _ = self.a.api(move |tcp, _udp, now| {
                        tcp.host_call(
                            now,
                            if abort {
                                TcpHostCall::Abort { name }
                            } else {
                                TcpHostCall::Close { name }
                            },
                        )
                    });
                }
            }
            8 | 9 => {
                // A UDP datagram from a.
                let destination = match self.rng.below(5) {
                    0 if ipv6 => Address::v6(v6(2)),
                    1 => Address::v4(v4(9)),
                    2 if ipv6 => Address::v6(v6(9)),
                    3 => Address::v4(0xffff_ffff),
                    _ => Address::v4(v4(2)),
                };
                let len = if self.rng.chance(20) {
                    1400 + self.rng.below(200) as usize
                } else {
                    1 + self.rng.below(600) as usize
                };
                let data = vec![0x33; len];
                let _ = self.a.api(move |_tcp, udp, now| {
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
            10 => {
                // The UDP socket's queue read by the user.
                let _ = self.a.api(|_, udp, now| {
                    let mut scratch = [0u8; 2048];
                    udp.call(now, ToUdp::Receive(0), &mut scratch)
                        .map(|x| format!("{x:?}"))
                });
            }
            11 => {
                // b sends UDP to a.
                let len = 1 + self.rng.below(1200) as usize;
                let data = vec![0x44; len];
                let mut scratch = [0u8; 16];
                let destination = if ipv6 && self.rng.chance(40) {
                    Address::v6(v6(1))
                } else {
                    Address::v4(v4(1))
                };
                let _ = self.b.up.udp.udp.call(
                    self.now,
                    ToUdp::Send(SendRequest {
                        src_port: UDP_PORT,
                        source: None,
                        destination,
                        dst_port: if self.rng.chance(80) { UDP_PORT } else { 9 },
                        data: &data,
                        options: &[],
                        ttl: None,
                        tos: None,
                        dont_fragment: false,
                        checksum_off: false,
                    }),
                    &mut scratch,
                );
            }
            12 => self.inject_icmp(),
            13 => self.inject_fragment(),
            14 => {
                // b sends on its connections.
                for name in self.names_b.into_iter().flatten() {
                    if let Some((first, _)) = self.b.up.tcp.host.send_room(name) {
                        let n = first.len().min(1 + self.rng.below(2000) as usize);
                        if n > 0 {
                            first[..n].fill(0x55);
                            let _ = self.b.up.tcp.host.host_call(
                                self.now,
                                TcpHostCall::SendWritten {
                                    name,
                                    count: n,
                                    urgent: false,
                                },
                            );
                        }
                    }
                }
            }
            _ => {
                // b reads what came.
                for name in self.names_b.into_iter().flatten() {
                    let (x, y) = self.b.up.tcp.host.readable(name);
                    let n = x.len() + y.len();
                    if n > 0 {
                        let _ = self
                            .b
                            .up
                            .tcp
                            .host
                            .host_call(self.now, TcpHostCall::ReceiveRead { name, count: n });
                    }
                }
            }
        }
    }

    /// ICMP to a: an Echo Request, a Fragmentation Needed about a UDP
    /// datagram a sent or about a TCP segment, a datagram of a protocol
    /// neither transport takes, or a Destination Unreachable.
    fn inject_icmp(&mut self) {
        let kind = self.rng.below(4);
        let packet = match kind {
            0 => {
                let mut icmp = vec![8, 0, 0, 0, 0, 7, 0, 1];
                icmp.extend_from_slice(&vec![0x61; self.rng.below(200) as usize]);
                let sum = fold(0, &icmp);
                icmp[2..4].copy_from_slice(&sum.to_be_bytes());
                let mut p = ipv4_header(v4(2), v4(1), 1, 20 + icmp.len(), 1, 0);
                p.extend_from_slice(&icmp);
                p
            }
            1 | 2 => {
                let (protocol, sport, dport) = if kind == 1 {
                    (17, UDP_PORT, UDP_PORT)
                } else {
                    (6, 40000 + self.rng.below(1000) as u16, 80)
                };
                let mut quote = ipv4_header(v4(1), v4(2), protocol, 1400, 9, 0x4000);
                quote.extend_from_slice(&sport.to_be_bytes());
                quote.extend_from_slice(&dport.to_be_bytes());
                quote.extend_from_slice(&[0, 0, 0, 1]);
                let mtu = [576u16, 1000, 1280, 1400][self.rng.below(4) as usize];
                let mut icmp = vec![3, 4, 0, 0, 0, 0];
                icmp.extend_from_slice(&mtu.to_be_bytes());
                icmp.extend_from_slice(&quote);
                let sum = fold(0, &icmp);
                icmp[2..4].copy_from_slice(&sum.to_be_bytes());
                let mut p = ipv4_header(v4(2), v4(1), 1, 20 + icmp.len(), 2, 0);
                p.extend_from_slice(&icmp);
                p
            }
            _ => {
                let mut p = ipv4_header(v4(2), v4(1), 132, 28, 3, 0);
                p.extend_from_slice(&[0; 8]);
                p
            }
        };
        let f = self.framed(packet, [0x08, 0x00]);
        self.deliver_to_a(&f);
    }

    /// One or both fragments of a UDP datagram to a's socket.
    fn inject_fragment(&mut self) {
        let payload_len = 600usize;
        let mut udp = Vec::new();
        udp.extend_from_slice(&UDP_PORT.to_be_bytes());
        udp.extend_from_slice(&UDP_PORT.to_be_bytes());
        udp.extend_from_slice(&((8 + payload_len) as u16).to_be_bytes());
        udp.extend_from_slice(&[0, 0]);
        udp.extend_from_slice(&vec![0x77; payload_len]);
        let id = self.rng.below(65536) as u16;
        let cut = 400;
        let mut first = ipv4_header(v4(2), v4(1), 17, 20 + cut, id, 0x2000);
        first.extend_from_slice(&udp[..cut]);
        let mut second = ipv4_header(v4(2), v4(1), 17, 20 + udp.len() - cut, id, (cut / 8) as u16);
        second.extend_from_slice(&udp[cut..]);
        let both = self.rng.chance(70);
        let f1 = self.framed(first, [0x08, 0x00]);
        let f2 = self.framed(second, [0x08, 0x00]);
        if self.rng.chance(50) {
            self.deliver_to_a(&f1);
            if both {
                self.deliver_to_a(&f2);
            }
        } else {
            self.deliver_to_a(&f2);
            if both {
                self.deliver_to_a(&f1);
            }
        }
    }

    /// b listens again on every row whose connection is gone.
    fn listen_b(&mut self) {
        for row in 0..ROWS {
            if self.names_b[row].is_some_and(|n| self.b.up.tcp.host.status(n).is_some()) {
                continue;
            }
            if let TcpHostAnswer::Named(name) = self.b.up.tcp.host.host_call(
                self.now,
                TcpHostCall::OpenPassive {
                    row,
                    local_port: 80,
                    bound: TcpBound::Any,
                },
            ) {
                self.names_b[row] = Some(name);
            }
        }
    }

    fn run(&mut self, steps: usize) {
        self.a.same_wake("configure");
        self.listen_b();
        self.settle(50);
        for step in 0..steps {
            if self.shape.unplug && step % 120 == 40 {
                self.unplugged = true;
            }
            if self.shape.unplug && step % 120 == 100 {
                self.unplugged = false;
            }
            while let Pulled::Up(_) = Takes::pull(&mut self.b.up.tcp.host, self.now) {}
            self.listen_b();
            for _ in 0..1 + self.rng.below(3) {
                self.random_action();
            }
            self.now += match self.rng.below(10) {
                0 => 0,
                1..=5 => 1 + self.rng.below(20),
                6..=7 => 100 + self.rng.below(900),
                8 => 1000 + self.rng.below(5000),
                _ => 10_000 + self.rng.below(60_000),
            };
            self.settle(20);
        }
    }
}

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
            let mut w = World::new(shape, seed);
            w.run(steps);
            w.a.counts
        }));
        match result {
            Ok(c) => {
                for (k, v) in &c.seen {
                    *total.seen.entry(k.clone()).or_default() += v;
                }
                total.calls += c.calls;
                total.frames_out += c.frames_out;
                total.frames_in += c.frames_in;
                total.octets_out += c.octets_out;
                total.emits += c.emits;
                total.fast_eth += c.fast_eth;
                total.short_eth += c.short_eth;
                total.deliver_ip += c.deliver_ip;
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

fn quiet(medium: LinkMedium, mtu: usize, ipv6: bool) -> World {
    let mut w = World::new(shape(medium, mtu, ipv6, 0, 0, false), 0);
    w.listen_b();
    w.settle(10);
    w
}

fn udp_send(w: &mut World, destination: Address, len: usize) {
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

fn tcp_open(w: &mut World, row: usize, remote: u32, port: u16) {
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
fn frag_needed_about_udp(w: &mut World) {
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
fn echo_request(w: &mut World) {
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

/// Each case alone; each must find the glue and the join the same.
#[test]
fn glue_against_the_join_single_cases() {
    let cases: [(&str, fn()); 8] = [
        ("icmp_too_big_for_udp", case_icmp_too_big_for_udp),
        ("pair_turn", case_pair_turn),
        ("unblocked_on_ip_done", case_unblocked_on_ip_done),
        ("pull_reaches_tcp_reports", case_pull_reaches_tcp_reports),
        ("tcp_arrival_mtu", case_tcp_arrival_mtu),
        ("ipv6_address_sync", case_ipv6_address_sync),
        ("udp_refusal_pulls", case_udp_refusal_pulls),
        ("udp_resolution_failure", case_udp_resolution_failure),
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
