//! The fused entrances against the layers called one at a time.
//! This checks the premise of the driven stack theorem.
//!
//! Each node `a` is two copies of the same interface given the same
//! inputs: `fused`, a [`Stack`] driven through the entrances
//! `fictionet-net` calls, and `layers`, the same link, IP and transports
//! driven through each layer's own calls (`Layer`, `Takes` and the
//! layers' API), in the order the fused code makes them, with every
//! shortcut of the fused code replaced by the layer call it stands for:
//!
//! * the link's `send_to` by `Layer::header` (bridge L2);
//! * the Ethernet header `emit_tcp_eth` writes by hand, and
//!   `wrap_resolved`, by `Layer::wrap` (bridge L3);
//! * the unicast IPv4 fast path of `deliver_frame_eth` by `Takes::arrive`
//!   of the link (bridge L4);
//! * `deliver_frame_ip` and the bare IP egress paths, which never ask the
//!   link, by the link's `Takes::arrive`, `Layer::header` and
//!   `Layer::wrap` (bridge L5);
//! * the stack's cached link deadline by `min(link.due, link.arp_due)`
//!   read after every call (`StackDriven.Own.link_due`);
//! * the family check `tx_ip_header` makes before asking IP by IP's
//!   `header` first and then the link's, the joined order.
//!
//! After every call both copies must answer the same, write the same
//! octets and give the same answer to every read `net` makes. A peer
//! `b`, a plain [`Stack`], answers `a` over a wire that drops, truncates
//! and reorders nothing unless a case says so.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

extern crate std;

use crate::tests::egress;
use crate::tests::harness::{Datagrams, Streams, Up, mac, sources, stack_at, v4, v6};
use crate::tests::worlds::{
    Copies, Counts, Reads, Shape, UDP_PORT, World, addresses, complete_short_eth, destinations,
    frame_kind, routing, tcp, transport_reads, udp,
};
use std::alloc::Global;
use std::format;
use std::println;
use std::string::String;
use std::{vec, vec::Vec};

use core::time::Duration;
use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Layer, Pulled, Retry, Sending, Takes, Told};
use fictionet_interface_datagrams::SendRefusal;
use fictionet_interface_datagrams_with_ports::{SendRequest, ToUdp};
use fictionet_interface_frames::Wire;
use fictionet_interface_packets::{Address4Request, AddressRequest, Frame, Taken};
use fictionet_interface_streams::tcp::TcpHostCall;
use fictionet_layer_ip::{Cidr4, Cidr6, Config as IpConfig, Ip, NO_CIDR4, NO_CIDR6, OwnedIp};
use fictionet_layer_link::{Config as LinkConfig, Link, Medium as LinkMedium, OwnedLink};
use fictionet_layer_tcp::Tcp;
use fictionet_layer_udp::{Addresses, Udp};
use fictionet_stack::{
    HostStack, IFACE_MAX_ADDR_COUNT, LowerStep, Routing, TcpEthStep, TcpIpStep, UdpEthStep,
    UdpIpStep, Upper,
};

// ---------------------------------------------------------------------
// The layers called one at a time.

/// A plan of the layered copy: the link's header and IP's.
#[derive(Clone, Copy, Debug)]
struct Plan {
    link_len: usize,
    hdr_len: usize,
    total: usize,
    frame_len: usize,
    ip_request: Option<fictionet_layer_ip::Send>,
    link_request: Frame<u32>,
}

/// What an egress step answered, in a form both copies give.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Step {
    None,
    Retry,
    Emit {
        hdr_len: usize,
        total: usize,
        frame_len: usize,
    },
}

/// A frame of the link's own (its length and padded length) or of IP's.
#[derive(Clone, Copy, Debug)]
enum Lower {
    Link(usize, usize),
    Ip(Plan),
}

impl Lower {
    fn frame_len(&self) -> usize {
        match self {
            Self::Link(_, f) => *f,
            Self::Ip(p) => p.frame_len,
        }
    }
}

/// The link, IP and the stack's own state (its clock, what it copies of
/// IP's configuration for the transports, and whose turn it is), each
/// layer called through its own calls.
struct Layers {
    last_now: u64,
    config_gen: u64,
    generation: u64,
    sources: (u32, u128),
    addresses: Addresses,
    sizes: (usize, usize),
    link: Link<OwnedLink<Global>>,
    ip: Ip<OwnedIp<Global>>,
    tcp_first: bool,
}

impl Layers {
    /// `Stack::new`: `Link::new`, `Ip::new`, the link's clock, and one
    /// `configure` with no address.
    fn new(
        medium: LinkMedium,
        address: [u8; 6],
        mtu: usize,
        sources: fictionet_layer_link::Sources,
        now: u64,
    ) -> Self {
        let link = Link::new(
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
        let ip = Ip::new(config, &limits, arenas).unwrap();
        let mut layers = Self {
            last_now: now,
            config_gen: 1,
            generation: 0,
            sources: (0, 0),
            addresses: Addresses::NONE,
            sizes: (0, 0),
            link,
            ip,
            tcp_first: true,
        };
        layers.link.advance(now);
        assert!(layers.configure(
            &[NO_CIDR4; IFACE_MAX_ADDR_COUNT],
            0,
            &[NO_CIDR6; IFACE_MAX_ADDR_COUNT],
            0,
            &Routing::NONE
        ));
        layers
    }

    /// `Stack::configure` as layer calls: IP's `add4`, the link's
    /// `address4`, `set_ipv4_broadcasts` and `request`, IP's routes,
    /// `configured` and `configure6`.
    fn configure(
        &mut self,
        addrs4: &[Cidr4; IFACE_MAX_ADDR_COUNT],
        addrs4_len: usize,
        addrs6: &[Cidr6; IFACE_MAX_ADDR_COUNT],
        addrs6_len: usize,
        routing: &Routing,
    ) -> bool {
        let now = self.last_now;
        let len4 = addrs4_len.min(IFACE_MAX_ADDR_COUNT);
        let len6 = addrs6_len.min(IFACE_MAX_ADDR_COUNT);
        if !Ip::<OwnedIp<Global>>::addrs_valid(&addrs4[..len4], &addrs6[..len6]) {
            return false;
        }
        let redirect = self.ip.host.take_redirect4(now);
        self.ip.host.v4_len = 0;
        while self.link.addresses_len > 0 {
            let held = self.link.addresses[0];
            self.link.address4(Address4Request::Withdraw(held));
        }
        let mut broadcasts = Vec::new();
        for cidr in &addrs4[..len4] {
            let added = self.ip.host.add4(*cidr);
            if added && cidr.prefix < 31 && broadcasts.len() < LinkConfig::DEFAULT.addresses {
                broadcasts.push(cidr.address | !fictionet_layer_ip::mask4(cidr.prefix));
            }
            self.link.address4(Address4Request::Install(cidr.address));
        }
        self.link.set_ipv4_broadcasts(&broadcasts);
        let mut at = 0;
        while at < self.link.nd.own_len {
            let held = self.link.nd.own[at].address;
            if addrs6[..len6].iter().any(|c| c.address == held) {
                at += 1;
            } else {
                self.link.request(now, AddressRequest::Withdraw(held));
            }
        }
        for cidr in &addrs6[..len6] {
            if self.link.nd.own_place(cidr.address) == self.link.nd.own_len {
                self.link.request(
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
        self.ip.host.clear_routes4();
        for r in &routing.routes4[..routing.routes4_len.min(routing.routes4.len())] {
            let _ = self.ip.host.add_route4(now, *r);
        }
        self.ip.host.clear_routes6();
        for r in &routing.routes6[..routing.routes6_len.min(routing.routes6.len())] {
            let _ = self.ip.host.add_route6(now, *r);
        }
        self.ip.configured();
        self.ip.set_gateway4(now, routing.gateway4, redirect);
        self.ip.configure6(now, &addrs6[..len6], routing.gateway6);
        self.copied();
        true
    }

    /// `Stack::copied`: what the stack keeps of IP's addresses and sizes.
    fn copied(&mut self) {
        let host = &self.ip.host;
        self.generation = host.configured6().changes;
        self.sources = (
            if host.v4_len > 0 {
                host.v4[0].address
            } else {
                0
            },
            if host.v6_len > 0 {
                host.v6[0].address
            } else {
                0
            },
        );
        let mut addresses = Addresses::NONE;
        for at in 0..addresses.v4.len() {
            if at < host.v4_len {
                addresses.v4[at] = host.v4[at].address;
            }
            if at < host.v6_len {
                addresses.v6[at] = host.v6[at].address;
            }
        }
        addresses.any_ip = self.ip.any_ip();
        self.addresses = addresses;
        let mtu = self.ip.mtu();
        self.sizes = (
            mtu.saturating_sub(fictionet_layer_ip::HEADER4),
            if self.link.ipv6_disabled() {
                0
            } else {
                mtu.saturating_sub(fictionet_layer_ip::HEADER6)
            },
        );
        self.config_gen += 1;
    }

    fn sync6(&mut self) -> bool {
        if self.ip.host.configured6().changes == self.generation {
            return false;
        }
        self.copied();
        true
    }

    fn link_due(&self) -> u64 {
        self.link.due.min(self.link.arp_due)
    }

    fn advance_clock(&mut self, raw: u64) -> u64 {
        let now = raw.max(self.last_now);
        self.last_now = now;
        now
    }

    /// The link's records taken by IP, one at a time; each may let the
    /// transports send what waited.
    fn drain_link_up(&mut self, up: &mut Up) {
        let now = self.last_now;
        loop {
            match Takes::pull(&mut self.link, now) {
                Pulled::Up(record) => {
                    assert!(matches!(
                        Takes::arrive(&mut self.ip, now, record),
                        Arrival::Done
                    ));
                    if let Some(hop) = Layer::take_failed_v6(&mut self.ip) {
                        up.failed_v6(now, hop);
                    }
                    up.unblocked();
                }
                Pulled::Taken => up.unblocked(),
                Pulled::Nothing => return,
            }
        }
    }

    /// The pull: the link's records to IP, then the transports' records.
    fn pull(&mut self, up: &mut Up) {
        if (self.link.owed_up_len > 0) | (self.last_now >= self.link_due()) {
            self.drain_link_up(up);
        }
        while !matches!(
            Takes::pull(&mut up.tcp.host, self.last_now),
            Pulled::Nothing
        ) {}
        while !matches!(Takes::pull(&mut up.udp.udp, self.last_now), Pulled::Nothing) {}
    }

    fn poll_maintenance_now(&mut self, up: &mut Up) -> bool {
        self.pull(up);
        self.sync6()
    }

    // -- ingress -------------------------------------------------------

    /// IP's arrival and the upper's, as core's chain makes them.
    fn ip_packet(
        ip: &mut Ip<OwnedIp<Global>>,
        up: &mut Up,
        now: u64,
        packet: fictionet_interface_packets::ToIp<&[u8]>,
    ) -> Option<Taken> {
        match Takes::arrive(ip, now, packet) {
            Arrival::Up(handed) => {
                if let Some(why) = up.arrive(now, handed) {
                    Takes::refused(ip, now, why);
                }
                if let Some(t) = up.too_big_taken() {
                    Told::told(ip, now, t);
                }
                None
            }
            Arrival::Held => {
                let refused = match Takes::held(&*ip) {
                    Some(record) => match up.arrive(now, record) {
                        Some(why) => Some(Takes::held_refused(&*ip, why)),
                        None => None,
                    },
                    None => None,
                };
                if let Some(t) = up.too_big_taken() {
                    Told::told(ip, now, t);
                }
                fictionet_core::layer::Holds::release(ip, now, refused);
                None
            }
            Arrival::Refused(why) => Some(why),
            Arrival::Done => {
                up.unblocked();
                None
            }
        }
    }

    /// One frame through the link's `arrive`, then IP and the upper. What
    /// it leaves owed up waits for the caller's next pull.
    fn deliver(&mut self, up: &mut Up, frame: &[u8]) {
        let now = self.last_now;
        match Takes::arrive(&mut self.link, now, Wire { bytes: frame }) {
            Arrival::Up(packet) => {
                if let Some(why) = Self::ip_packet(&mut self.ip, up, now, packet) {
                    Takes::refused(&mut self.link, now, why);
                    up.unblocked();
                }
            }
            Arrival::Held => up.unblocked(),
            Arrival::Refused(_) => {}
            Arrival::Done => {
                Layer::unblocked(&mut self.ip);
                up.unblocked();
            }
        }
    }

    // -- egress --------------------------------------------------------

    fn needs_ip_drain(&self) -> bool {
        let host = &self.ip.host;
        let now = self.last_now;
        ((host.reports.len | host.icmp.len) != 0)
            | (self.ip.reasm.wake() <= now)
            | (host.want_wake <= now)
            | ((host.routes4_len | host.routes6_len) != 0)
    }

    fn link_own(&mut self) -> Option<Lower> {
        let h = Layer::prepare(&mut self.link, self.last_now)?;
        Some(Lower::Link(h.len, h.len.max(h.least)))
    }

    /// The link's own frame, else IP's own: the link's clock, then IP's
    /// path MTU clock, move first.
    fn prepare_lower(&mut self) -> Option<Lower> {
        let now = self.last_now;
        self.link.advance(now);
        if (self.link.owed_len > 0) | (now >= self.link_due())
            && let Some(l) = self.link_own()
        {
            return Some(l);
        }
        self.ip.host.path_mtu_clock(now);
        if !self.needs_ip_drain() {
            return None;
        }
        let unit = Layer::prepare(&mut self.ip, now)?;
        match Layer::header(&mut self.link, &unit.requested) {
            Sending::Now(h) => {
                let total = h.len + unit.len;
                Some(Lower::Ip(Plan {
                    link_len: h.len,
                    hdr_len: h.len,
                    total,
                    frame_len: total.max(h.least),
                    ip_request: None,
                    link_request: unit.requested,
                }))
            }
            Sending::Later => {
                let retry = Layer::want_retry(&mut self.link, now, &unit.requested);
                let next = self.link_own();
                match retry {
                    Some(Retry::OnLowerProgress) if next.is_none() => {
                        let wake = Layer::wake(&self.link);
                        let retry = if (now < wake) && (wake < u64::MAX) {
                            Retry::At(wake)
                        } else {
                            Retry::OnLowerProgress
                        };
                        Layer::deferred_for(&mut self.ip, now, retry);
                    }
                    Some(retry) => Layer::deferred_for(&mut self.ip, now, retry),
                    None => Layer::deferred(&mut self.ip, now),
                }
                next
            }
            Sending::Never(why) => {
                Layer::unsent(&mut self.ip, now, why);
                self.link_own()
            }
        }
    }

    fn emit_lower(&mut self, step: Lower, out: &mut [u8]) {
        let now = self.last_now;
        match step {
            Lower::Link(len, frame_len) => {
                Layer::emit(&mut self.link, now, &mut out[..len]);
                Layer::lower_progress(&mut self.ip);
                out[len..frame_len].fill(0);
            }
            Lower::Ip(plan) => {
                Layer::emit(&mut self.ip, now, &mut out[plan.link_len..plan.total]);
                Layer::wrap(
                    &mut self.link,
                    now,
                    &plan.link_request,
                    &mut out[..plan.total],
                );
                out[plan.total..plan.frame_len].fill(0);
            }
        }
    }

    fn path_mtu(&self, destination: &Address) -> u32 {
        match destination {
            Address::V4(d) => {
                self.ip.host.payload_max4(u32::from_be_bytes(*d))
                    + fictionet_layer_ip::HEADER4 as u32
            }
            Address::V6(d) => {
                self.ip.host.payload_max6(u128::from_be_bytes(*d))
                    + fictionet_layer_ip::HEADER6 as u32
            }
        }
    }

    /// A transport's unit `unit` through IP's `header`, then the link's:
    /// the plan, or `Retry` after the layers' calls on a wait (`want`,
    /// then the transport's `deferred`) or a refusal (its `unsent`).
    fn plan<L: Layer<Requested = fictionet_layer_ip::Send, Unsendable = SendRefusal>>(
        &mut self,
        transport: &mut L,
        unit: fictionet_core::layer::Header<fictionet_layer_ip::Send>,
    ) -> Result<Plan, Step> {
        let now = self.last_now;
        let iph = match Layer::header(&mut self.ip, &unit.requested) {
            Sending::Now(h) => h,
            Sending::Later => {
                Layer::want(&mut self.ip, now, &unit.requested);
                Layer::deferred(transport, now);
                return Err(Step::Retry);
            }
            Sending::Never(why) => {
                Layer::unsent(transport, now, why);
                return Err(Step::Retry);
            }
        };
        match Layer::header(&mut self.link, &iph.requested) {
            Sending::Now(lh) => {
                let hdr_len = lh.len + iph.len;
                let total = hdr_len + unit.len;
                Ok(Plan {
                    link_len: lh.len,
                    hdr_len,
                    total,
                    frame_len: total.max(lh.least),
                    ip_request: Some(unit.requested),
                    link_request: iph.requested,
                })
            }
            Sending::Later => {
                Layer::want(&mut self.link, now, &iph.requested);
                if let Some(hop) = Layer::resolving_v6(&mut self.link, &iph.requested) {
                    Layer::waiting_for_v6(transport, hop);
                }
                Layer::deferred(transport, now);
                Err(Step::Retry)
            }
            Sending::Never(why) => {
                Layer::unsent(transport, now, why);
                Err(Step::Retry)
            }
        }
    }

    /// TCP's next segment; the turn as core's `Pair` keeps it.
    fn prepare_tcp(&mut self, tcp: &mut Tcp<Streams>) -> Result<Plan, Step> {
        let Some(unit) = Layer::prepare(tcp, self.last_now) else {
            return Err(Step::None);
        };
        self.tcp_first = true;
        let planned = self.plan(tcp, unit);
        if planned.is_err() {
            self.tcp_first = false;
        }
        planned
    }

    /// UDP's next datagram; the turn as core's `Pair` keeps it.
    fn prepare_udp(&mut self, udp: &mut Udp<Datagrams>) -> Result<Plan, Step> {
        let Some(unit) = Layer::prepare(udp, self.last_now) else {
            return Err(Step::None);
        };
        self.tcp_first = false;
        let planned = self.plan(udp, unit);
        if planned.is_err() {
            self.tcp_first = true;
        }
        planned
    }

    fn wrap_out<L: Layer<Requested = fictionet_layer_ip::Send>>(
        &mut self,
        transport: &mut L,
        plan: &Plan,
        out: &mut [u8],
    ) {
        let now = self.last_now;
        Layer::emit(transport, now, &mut out[plan.hdr_len..plan.total]);
        Layer::wrap(
            &mut self.ip,
            now,
            plan.ip_request.as_ref().unwrap(),
            &mut out[plan.link_len..plan.total],
        );
        Layer::wrap(
            &mut self.link,
            now,
            &plan.link_request,
            &mut out[..plan.total],
        );
        out[plan.total..plan.frame_len].fill(0);
    }

    fn emit_tcp(&mut self, tcp: &mut Tcp<Streams>, plan: &Plan, out: &mut [u8]) {
        self.wrap_out(tcp, plan, out);
        self.tcp_first = false;
    }

    fn emit_udp(&mut self, udp: &mut Udp<Datagrams>, plan: &Plan, out: &mut [u8]) {
        self.wrap_out(udp, plan, out);
        self.tcp_first = true;
    }

    // -- reads -----------------------------------------------------------

    fn lower_wake(&self) -> u64 {
        Layer::wake(&self.link).min(Layer::wake(&self.ip))
    }
}

// ---------------------------------------------------------------------
// What `net` reads, from either copy.

fn fused_reads(s: &HostStack, up: &Up, raw: u64) -> Reads {
    let wake = Layer::wake(&up.tcp.host).min(Layer::wake(&up.udp.udp));
    let mut r = Reads {
        last_now: s.last_now(),
        config_gen: s.config_gen(),
        sources: s.sources(),
        addresses: s.addresses(),
        sizes: s.sizes(),
        payload_max: s.ip.host.payload_max,
        path_mtu: destinations().iter().map(|d| s.path_mtu(d)).collect(),
        reassembly_timeout: s.reassembly_timeout(),
        any_ip: s.any_ip(),
        receive_limit: s.receive_limit(),
        link_owed: s.link.owed_len > 0,
        needs_link_drain: s.needs_link_drain(),
        needs_ip_drain: s.needs_ip_drain(),
        tcp_first: s.tcp_first(),
        lower_wake: s.lower_wake(),
        next_poll_ms: s.next_poll_ms(raw, wake),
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
    transport_reads(&up.tcp.host, &up.udp.udp, &mut r);
    r
}

fn layered_reads(l: &Layers, up: &Up, raw: u64) -> Reads {
    let wake = Layer::wake(&up.tcp.host).min(Layer::wake(&up.udp.udp));
    let now = raw.max(l.last_now);
    let at = l.lower_wake().min(wake);
    let next = if at == u64::MAX {
        None
    } else {
        Some(at.max(now))
    };
    let host = &l.ip.host;
    let mut r = Reads {
        last_now: l.last_now,
        config_gen: l.config_gen,
        sources: l.sources,
        addresses: l.addresses,
        sizes: l.sizes,
        payload_max: host.payload_max,
        path_mtu: destinations().iter().map(|d| l.path_mtu(d)).collect(),
        reassembly_timeout: Duration::from_millis(l.ip.reassembly_timeout_ms()),
        any_ip: l.ip.any_ip(),
        receive_limit: l.link.receive_limit(),
        link_owed: l.link.owed_len > 0,
        needs_link_drain: (l.link.owed_len > 0) | (l.last_now >= l.link_due()),
        needs_ip_drain: l.needs_ip_drain(),
        tcp_first: l.tcp_first,
        lower_wake: l.lower_wake(),
        next_poll_ms: next,
        has_group4: host.has_group4(0xe000_0001),
        udp_max_sizes: destinations()
            .iter()
            .map(|d| match d {
                Address::V4(b) => {
                    let (a, s) =
                        l.ip.max_sizes4(l.last_now, (v4(1), u32::from_be_bytes(*b), 0));
                    (a as usize, s as usize)
                }
                Address::V6(b) => {
                    let (a, s) = l.ip.max_sizes6(u128::from_be_bytes(*b));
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
    transport_reads(&up.tcp.host, &up.udp.udp, &mut r);
    r
}

// ---------------------------------------------------------------------
// One interface twice: fused and layered.

struct Twin {
    fused: HostStack,
    fused_up: Up,
    layers: Layers,
    layers_up: Up,
    ethernet: bool,
    raw: u64,
    counts: Counts,
    tag: String,
}

impl Copies for Twin {
    fn new(shape: Shape, start: u64, tag: String) -> Self {
        let (medium, mtu, last) = (shape.medium, shape.mtu, 1);
        let mut fused = stack_at(medium, last, mtu, start);
        let mut layers = Layers::new(medium, mac(last), mtu, sources(last), start);
        let (a4, a6, n6) = addresses(last, shape.ipv6);
        assert!(fused.configure(&a4, 1, &a6, n6, &routing()));
        assert!(layers.configure(&a4, 1, &a6, n6, &routing()));
        let twin = Self {
            fused,
            fused_up: egress::upper(tcp(last), udp(last), mtu as u32, UDP_PORT),
            layers,
            layers_up: egress::upper(tcp(last), udp(last), mtu as u32, UDP_PORT),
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
        match (entrance % 2, self.ethernet) {
            (0, _) => self.fused.deliver_frame(&mut self.fused_up, frame),
            (_, true) => {
                if frame.len() >= fictionet_layer_link::MIN_FRAME {
                    self.counts.fast_eth += 1;
                }
                self.fused.deliver_frame_eth(&mut self.fused_up, frame)
            }
            (_, false) => {
                self.counts.deliver_ip += 1;
                self.fused.deliver_frame_ip(&mut self.fused_up, frame)
            }
        }
        if self.ethernet && complete_short_eth(frame) {
            self.counts.short_eth += 1;
        }
        self.layers.deliver(&mut self.layers_up, frame);
        self.count("deliver");
        self.sync6();
    }

    /// One poll of `net`'s: clock, the pull, then the egress steps in core's
    /// join's order (the link's and IP's own, then the transport whose turn
    /// it is, the other when it has nothing; after `Retry` only the link's
    /// and IP's own, then the end), every call made on both copies and
    /// compared.
    fn poll(&mut self, raw: u64) -> Vec<Vec<u8>> {
        let mut out = Vec::new();
        self.clock(raw);
        self.maintenance();
        for _ in 0..512 {
            if self.lower(&mut out).is_some() {
                continue;
            }
            let step = if self.fused.tcp_first() {
                match self.tcp_step(&mut out) {
                    Step::None => self.udp_step(&mut out),
                    step => step,
                }
            } else {
                match self.udp_step(&mut out) {
                    Step::None => self.tcp_step(&mut out),
                    step => step,
                }
            };
            match step {
                Step::Emit { .. } => {}
                Step::Retry => match self.lower(&mut out) {
                    // The unit waits on the link, which asks for its next
                    // hop.
                    Some(true) => self.counts.drains += 1,
                    Some(false) => {}
                    None => return out,
                },
                Step::None => return out,
            }
        }
        panic!("{}: the egress never ended", self.tag);
    }

    fn tcp(&self) -> &Tcp<Streams> {
        &self.fused_up.tcp.host
    }

    fn api<T: std::fmt::Debug + PartialEq>(
        &mut self,
        call: impl Fn(&mut Tcp<Streams>, &mut Udp<Datagrams>, u64) -> T,
    ) -> T {
        let now = self.fused.last_now();
        let fused = &mut self.fused_up;
        let a = call(&mut fused.tcp.host, &mut fused.udp.udp, now);
        let layers = &mut self.layers_up;
        let b = call(&mut layers.tcp.host, &mut layers.udp.udp, now);
        assert_eq!(a, b, "{}: API call answered differently", self.tag);
        self.count("api");
        a
    }
}

impl Twin {
    /// Both copies give the same answer to every read.
    fn same(&self, call: &str) {
        let f = fused_reads(&self.fused, &self.fused_up, self.raw);
        let l = layered_reads(&self.layers, &self.layers_up, self.raw);
        assert_eq!(f, l, "{}: reads differ after {call}", self.tag);
    }

    fn count(&mut self, call: &str) {
        self.counts.calls += 1;
        self.same(call);
    }

    /// `advance_time`: the stack's clock. The layers' clocks move when
    /// they are next called.
    fn clock(&mut self, raw: u64) {
        self.raw = raw;
        let a = self.fused.advance_clock(raw);
        let b = self.layers.advance_clock(raw);
        assert_eq!(a, b);
        self.count("advance_clock");
    }

    fn maintenance(&mut self) {
        let a = self.fused.poll_maintenance_now(&mut self.fused_up);
        let b = self.layers.poll_maintenance_now(&mut self.layers_up);
        assert_eq!(a, b, "{}: poll_maintenance_now", self.tag);
        self.count("poll_maintenance_now");
    }

    fn sync6(&mut self) {
        let a = self.fused.sync6();
        let b = self.layers.sync6();
        assert_eq!(a, b, "{}: sync6", self.tag);
        self.count("sync6");
    }

    fn frames(&mut self, a: Vec<u8>, b: Vec<u8>, call: &str, out: &mut Vec<Vec<u8>>) {
        assert_eq!(a, b, "{}: frames written by {call} differ", self.tag);
        let kind = frame_kind(&a, self.ethernet);
        *self
            .counts
            .seen
            .entry(format!("{call} {kind}"))
            .or_default() += 1;
        self.counts.frames_out += 1;
        self.counts.octets_out += a.len() as u64;
        out.push(a);
    }

    fn step(&mut self, a: Step, b: Step, call: &str) {
        assert_eq!(a, b, "{}: {call} answered differently", self.tag);
        match a {
            Step::Emit { .. } => self.counts.emits += 1,
            Step::Retry => self.counts.retries += 1,
            Step::None => {}
        }
    }

    /// The link's or IP's own frame on both copies, compared: `None` when
    /// there was none, else whether it was the link's.
    fn lower(&mut self, out: &mut Vec<Vec<u8>>) -> Option<bool> {
        let a = self.fused.prepare_lower();
        let b = self.layers.prepare_lower();
        self.count("prepare_lower");
        let (pa, pb) = match (a, b) {
            (None, None) => return None,
            (Some(pa), Some(pb)) => (pa, pb),
            (a, b) => panic!("{}: prepare_lower answered {a:?} and {b:?}", self.tag),
        };
        match (pa, pb) {
            (LowerStep::Link(_), Lower::Link(..)) | (LowerStep::Ip(_), Lower::Ip(_)) => {}
            (a, b) => panic!("{}: prepare_lower answered {a:?} and {b:?}", self.tag),
        }
        assert_eq!(
            pa.frame_len(),
            pb.frame_len(),
            "{}: prepare_lower",
            self.tag
        );
        let mut fa = vec![0xa5; pa.frame_len()];
        let mut fb = vec![0x5a; pb.frame_len()];
        self.fused.emit_lower(&pa, &mut fa);
        self.layers.emit_lower(pb, &mut fb);
        self.frames(fa, fb, "emit_lower", out);
        self.count("emit_lower");
        Some(matches!(pa, LowerStep::Link(_)))
    }

    fn tcp_step(&mut self, out: &mut Vec<Vec<u8>>) -> Step {
        let b = self.layers.prepare_tcp(&mut self.layers_up.tcp.host);
        let sb = match &b {
            Ok(p) => Step::Emit {
                hdr_len: p.hdr_len,
                total: p.total,
                frame_len: if self.ethernet { p.frame_len } else { p.total },
            },
            Err(s) => *s,
        };
        if self.ethernet {
            let a = self.fused.prepare_tcp_eth(&mut self.fused_up.tcp.host);
            let sa = match a {
                TcpEthStep::None => Step::None,
                TcpEthStep::Retry => Step::Retry,
                TcpEthStep::Local(_) => panic!("nothing here goes to the host itself"),
                TcpEthStep::Emit(p) => Step::Emit {
                    hdr_len: p.hdr_len,
                    total: p.total,
                    frame_len: p.frame_len,
                },
            };
            self.step(sa, sb, "prepare_tcp_eth");
            self.count("prepare_tcp_eth");
            if let (TcpEthStep::Emit(pa), Ok(pb)) = (a, b) {
                let mut fa = vec![0xa5; pa.frame_len];
                let mut fb = vec![0x5a; pb.frame_len];
                self.fused
                    .emit_tcp_eth(&mut self.fused_up.tcp.host, &pa, &mut fa);
                self.layers
                    .emit_tcp(&mut self.layers_up.tcp.host, &pb, &mut fb);
                self.frames(fa, fb, "emit_tcp_eth", out);
                self.count("emit_tcp_eth");
            }
        } else {
            let a = self.fused.prepare_tcp_ip(&mut self.fused_up.tcp.host);
            let sa = match a {
                TcpIpStep::None => Step::None,
                TcpIpStep::Retry => Step::Retry,
                TcpIpStep::Local(_) => panic!("nothing here goes to the host itself"),
                TcpIpStep::Emit(p) => Step::Emit {
                    hdr_len: p.hdr_len,
                    total: p.total,
                    frame_len: p.total,
                },
            };
            self.step(sa, sb, "prepare_tcp_ip");
            self.count("prepare_tcp_ip");
            if let (TcpIpStep::Emit(pa), Ok(pb)) = (a, b) {
                let mut fa = vec![0xa5; pa.total];
                let mut fb = vec![0x5a; pb.frame_len];
                self.fused
                    .emit_tcp_ip(&mut self.fused_up.tcp.host, &pa, &mut fa);
                self.layers
                    .emit_tcp(&mut self.layers_up.tcp.host, &pb, &mut fb);
                self.frames(fa, fb, "emit_tcp_ip", out);
                self.count("emit_tcp_ip");
            }
        }
        sb
    }

    fn udp_step(&mut self, out: &mut Vec<Vec<u8>>) -> Step {
        let b = self.layers.prepare_udp(&mut self.layers_up.udp.udp);
        let sb = match &b {
            Ok(p) => Step::Emit {
                hdr_len: p.hdr_len,
                total: p.total,
                frame_len: if self.ethernet { p.frame_len } else { p.total },
            },
            Err(s) => *s,
        };
        if self.ethernet {
            let a = self.fused.prepare_udp_eth(&mut self.fused_up.udp.udp);
            let sa = match a {
                UdpEthStep::None => Step::None,
                UdpEthStep::Retry => Step::Retry,
                UdpEthStep::Local(_) => panic!("nothing here goes to the host itself"),
                UdpEthStep::Emit(p) => Step::Emit {
                    hdr_len: p.hdr_len,
                    total: p.total,
                    frame_len: p.frame_len,
                },
            };
            self.step(sa, sb, "prepare_udp_eth");
            self.count("prepare_udp_eth");
            if let (UdpEthStep::Emit(pa), Ok(pb)) = (a, b) {
                let mut fa = vec![0xa5; pa.frame_len];
                let mut fb = vec![0x5a; pb.frame_len];
                self.fused
                    .emit_udp_eth(&mut self.fused_up.udp.udp, &pa, &mut fa);
                self.layers
                    .emit_udp(&mut self.layers_up.udp.udp, &pb, &mut fb);
                self.frames(fa, fb, "emit_udp_eth", out);
                self.count("emit_udp_eth");
            }
        } else {
            let a = self.fused.prepare_udp_ip(&mut self.fused_up.udp.udp);
            let sa = match a {
                UdpIpStep::None => Step::None,
                UdpIpStep::Retry => Step::Retry,
                UdpIpStep::Local(_) => panic!("nothing here goes to the host itself"),
                UdpIpStep::Emit(p) => Step::Emit {
                    hdr_len: p.hdr_len,
                    total: p.total,
                    frame_len: p.total,
                },
            };
            self.step(sa, sb, "prepare_udp_ip");
            self.count("prepare_udp_ip");
            if let (UdpIpStep::Emit(pa), Ok(pb)) = (a, b) {
                let mut fa = vec![0xa5; pa.total];
                let mut fb = vec![0x5a; pb.frame_len];
                self.fused
                    .emit_udp_ip(&mut self.fused_up.udp.udp, &pa, &mut fa);
                self.layers
                    .emit_udp(&mut self.layers_up.udp.udp, &pb, &mut fb);
                self.frames(fa, fb, "emit_udp_ip", out);
                self.count("emit_udp_ip");
            }
        }
        sb
    }
}

// ---------------------------------------------------------------------
// The worlds the two copies run in.

fn run_case(shape: Shape, seeds: u64, steps: usize) -> Counts {
    let mut total = Counts::default();
    for seed in 0..seeds {
        let mut w = World::<Twin>::new(shape, seed);
        w.run(steps);
        total.add(&w.a.counts);
    }
    println!("{shape:?}: {seeds} seeds x {steps} steps: {total:?}");
    assert!(total.frames_out > 0);
    total
}

#[test]
fn over_ip() {
    let shape = Shape {
        medium: LinkMedium::Ip,
        mtu: 1500,
        ipv6: true,
        drop: 5,
        cut: 3,
        unplug: false,
    };
    let c = run_case(shape, 48, 400);
    assert!(c.deliver_ip > 0);
}

#[test]
fn over_ip_without_ipv6() {
    let shape = Shape {
        medium: LinkMedium::Ip,
        mtu: 1000,
        ipv6: true,
        drop: 5,
        cut: 3,
        unplug: false,
    };
    run_case(shape, 12, 200);
}

#[test]
fn over_ethernet() {
    let shape = Shape {
        medium: LinkMedium::Ethernet,
        mtu: 1500,
        ipv6: true,
        drop: 5,
        cut: 10,
        unplug: false,
    };
    let c = run_case(shape, 48, 400);
    assert!(c.fast_eth > 0 && c.short_eth > 0);
}

#[test]
fn over_ethernet_ipv4_only() {
    let shape = Shape {
        medium: LinkMedium::Ethernet,
        mtu: 1500,
        ipv6: false,
        drop: 5,
        cut: 10,
        unplug: false,
    };
    run_case(shape, 12, 200);
}

/// The peer goes away for stretches: address resolution fails, the link
/// reports the hop unreachable, the fused paths refuse the segment or
/// datagram (`Never(LocalNetwork)`) where the layers do.
#[test]
fn over_ethernet_with_the_peer_unplugged() {
    let shape = Shape {
        medium: LinkMedium::Ethernet,
        mtu: 1500,
        ipv6: true,
        drop: 0,
        cut: 0,
        unplug: true,
    };
    let c = run_case(shape, 16, 360);
    assert!(c.retries > 0 && c.drains > 0);
}

#[test]
fn over_ip_with_the_peer_unplugged() {
    let shape = Shape {
        medium: LinkMedium::Ip,
        mtu: 1500,
        ipv6: true,
        drop: 0,
        cut: 0,
        unplug: true,
    };
    run_case(shape, 8, 360);
}

/// A datagram to an IPv6 neighbour gone stale: the link's wrap starts
/// Neighbor Unreachability Detection (RFC 4861 7.3.3, DELAY), which sets
/// a link timer the stack's cached deadline must follow.
#[test]
fn a_datagram_to_a_stale_ipv6_neighbour() {
    let shape = Shape {
        medium: LinkMedium::Ethernet,
        mtu: 1500,
        ipv6: true,
        drop: 0,
        cut: 0,
        unplug: false,
    };
    let mut w = World::<Twin>::new(shape, 0);
    w.settle(50);
    let send = |w: &mut World<Twin>| {
        let _ = w.a.api(|_, udp, now| {
            let mut scratch = [0u8; 16];
            udp.call(
                now,
                ToUdp::Send(SendRequest {
                    src_port: UDP_PORT,
                    source: None,
                    destination: Address::v6(v6(2)),
                    dst_port: UDP_PORT,
                    data: &[1; 100],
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
    };
    for gap in [1, 40_000, 1, 90_000, 3, 7_000, 60_000] {
        w.now += gap;
        send(&mut w);
        w.settle(50);
        for _ in 0..10 {
            w.now += 1000;
            w.settle(50);
        }
    }
    assert!(
        w.a.counts
            .seen
            .get("emit_udp_eth v6 17")
            .copied()
            .unwrap_or(0)
            >= 7
    );
}

/// A bare IP link below 1280 octets (IPv6 off), seed 0, settled.
fn bare_ip_without_ipv6() -> World<Twin> {
    let shape = Shape {
        medium: LinkMedium::Ip,
        mtu: 1000,
        ipv6: true,
        drop: 0,
        cut: 0,
        unplug: false,
    };
    let mut w = World::<Twin>::new(shape, 0);
    w.settle(10);
    w
}

/// A UDP datagram to an IPv6 address over a bare IP link without IPv6.
/// The layers answer in the joined order, IP's header first (IP may
/// answer `Later` or refuse for its own reason) and only then the
/// link's; the fused path must answer the same.
#[test]
fn a_udp_datagram_to_ipv6_over_a_bare_ip_link_without_ipv6() {
    let mut w = bare_ip_without_ipv6();
    let _ = w.a.api(|_, udp, now| {
        let mut scratch = [0u8; 16];
        udp.call(
            now,
            ToUdp::Send(SendRequest {
                src_port: UDP_PORT,
                source: None,
                destination: Address::v6(v6(2)),
                dst_port: UDP_PORT,
                data: &[1; 100],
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
    for _ in 0..5 {
        w.now += 1000;
        w.settle(10);
    }
}

/// A TCP SYN to an IPv6 address over a bare IP link without IPv6, as
/// above.
#[test]
fn a_tcp_syn_to_ipv6_over_a_bare_ip_link_without_ipv6() {
    let mut w = bare_ip_without_ipv6();
    let _ = w.a.api(|tcp, _, now| {
        tcp.host_call(
            now,
            TcpHostCall::OpenActive {
                row: 0,
                local_address: Address::v6(v6(1)),
                local_port: 40000,
                remote_address: Address::v6(v6(2)),
                remote_port: 80,
            },
        )
    });
    for _ in 0..5 {
        w.now += 1000;
        w.settle(10);
    }
}
