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

#[path = "support/egress.rs"]
mod egress;

use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Layer, Pulled, Retry, Sending, Takes, Told};
use fictionet_interface_datagrams::SendRefusal;
use fictionet_interface_datagrams_with_ports::{BindOutcome, BindRequest, SendRequest, ToUdp};
use fictionet_interface_frames::Wire;
use fictionet_interface_packets::{Address4Request, AddressRequest, Frame, Taken};
use fictionet_interface_streams::tcp::{TcpBound, TcpHostAnswer, TcpHostCall, TcpName};
use fictionet_layer_ip::{
    ADDRESSES as IP_ADDRESSES, Arenas as IpArenas, Cidr4, Cidr6, Config as IpConfig, FREE, Ip,
    Limits as IpLimits, NO_CIDR4, NO_CIDR6, NO_MESSAGE, NO_PMTU4, NO_PMTU6, NO_ROUTE4, NO_ROUTE6,
    PMTU4_SLOTS, PMTU6_SLOTS, QUEUE, ROUTES as IP_ROUTES, SLOTS, Version,
};
use fictionet_layer_link::{
    Arenas as LinkArenas, Arrays as LinkArrays, Config as LinkConfig, Link, Medium as LinkMedium,
};
use fictionet_layer_tcp::{
    Arenas as TcpArenas, Config as TcpConfig, Conn, EARLY_RUNS, Memory as TcpMemory, NO_RESET,
    Owed as TcpOwed, RESETS, Run, Tcp, runs_for,
};
use fictionet_layer_udp::{
    Addresses, Arenas as UdpArenas, Bootstrap, Config as UdpConfig, HostConfig, MIN_RECEIVE_BUFFER,
    Memory as UdpMemory, Meta, Queue, Socket, SourceCheck, Udp, layout,
};
use fictionet_stack::{
    AUX_GEN_BIT, IFACE_MAX_ADDR_COUNT, IpArena, LowerStep, Routing, STANDARD_MESSAGES,
    STANDARD_REASSEMBLY, Stack, TcpEthStep, TcpIpStep, Transports, UdpEthStep, UdpIpStep, Upper,
    config_gen_hash,
};

// ---------------------------------------------------------------------
// Memory of the transports.

struct Streams;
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

type Up = Transports<Streams, Datagrams>;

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
        deferred: false,
        wait_v6: fictionet_layer_udp::WaitV6::None,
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
    let mut udp: Udp<Datagrams> = Udp::new(
        &config,
        &host,
        UdpArenas {
            rows: vec![row],
            addresses: Addresses::NONE,
        },
    )
    .unwrap();
    assert!(matches!(
        udp.rows[0].bind(&BindRequest {
            address: None,
            port: UDP_PORT,
            remote: None,
        }),
        BindOutcome::Bound(_)
    ));
    udp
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

const fn rotl64(x: u64, bits: u32) -> u64 {
    x.rotate_left(bits)
}

fn addresses_hash(addresses: &Addresses) -> u64 {
    let mut h = 0u64;
    for at in 0..addresses.v4.len() {
        h = rotl64(h, 13)
            ^ (addresses.v4[at] as u64)
            ^ rotl64(addresses.v6[at] as u64, 29)
            ^ rotl64((addresses.v6[at] >> 64) as u64, 47);
    }
    h ^ (addresses.any_ip as u64)
}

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
    link: Link<LinkArrays>,
    ip: Ip<IpArena<STANDARD_REASSEMBLY, STANDARD_MESSAGES>>,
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
            LinkArenas::arrays(),
            medium,
            address,
            sources,
            mtu as u32,
        )
        .unwrap();
        let limits = IpLimits::new(
            STANDARD_MESSAGES / QUEUE,
            fictionet_layer_ip::data_in(STANDARD_REASSEMBLY, SLOTS),
        );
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
        let ip = Ip::new(IpConfig::new(mtu), &limits, arenas).unwrap();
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
        if !Ip::<IpArena<STANDARD_REASSEMBLY, STANDARD_MESSAGES>>::addrs_valid(
            &addrs4[..len4],
            &addrs6[..len6],
        ) {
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
        self.ip.host.config.gateway4 = routing.gateway4;
        self.ip.host.clear_routes4();
        for r in &routing.routes4[..routing.routes4_len.min(routing.routes4.len())] {
            let _ = self.ip.host.add_route4(*r);
        }
        self.ip.host.clear_routes6();
        for r in &routing.routes6[..routing.routes6_len.min(routing.routes6.len())] {
            let _ = self.ip.host.add_route6(*r);
        }
        self.ip.configured();
        self.ip.host.keep_redirect4(now, redirect);
        self.ip.host.revalidate_owed(now, Version::V4);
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
        addresses.any_ip = host.config.any_ip;
        self.addresses = addresses;
        let mtu = host.config.mtu;
        self.sizes = (
            mtu.saturating_sub(fictionet_layer_ip::HEADER4),
            if self.link.ipv6_disabled() {
                0
            } else {
                mtu.saturating_sub(fictionet_layer_ip::HEADER6)
            },
        );
        let base = config_gen_hash(self.sources.0, self.sources.1, self.sizes.0, self.sizes.1);
        let gw4 = u64::from(host.config.gateway4);
        let gw6 = host.config.gateway6;
        let extra = rotl64(gw4, 11)
            ^ rotl64(gw6 as u64, 23)
            ^ rotl64((gw6 >> 64) as u64, 41)
            ^ rotl64(self.generation, 7)
            ^ addresses_hash(&self.addresses);
        self.config_gen = ((base ^ extra) | 1) & !AUX_GEN_BIT;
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
        while !matches!(Takes::pull(&mut up.tcp, self.last_now), Pulled::Nothing) {}
        while !matches!(Takes::pull(&mut up.udp, self.last_now), Pulled::Nothing) {}
    }

    fn poll_maintenance_now(&mut self, up: &mut Up) -> bool {
        self.pull(up);
        self.sync6()
    }

    // -- ingress -------------------------------------------------------

    /// IP's arrival and the upper's, as core's chain makes them.
    fn ip_packet(
        ip: &mut Ip<IpArena<STANDARD_REASSEMBLY, STANDARD_MESSAGES>>,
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
        host.identification_retry_due(now)
            || ((host.icmp.len > 0)
                | (self.ip.reasm.wake() <= now)
                | (host.want_wake <= now)
                | ((host.routes4_len | host.routes6_len) != 0))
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
            (payload > 0 || frame[start + 6] == 59) && len >= start + 40 + payload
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
    link_mtu: (u32, u32),
    path_mtu: Vec<u32>,
    reassembly_timeout_ms: u64,
    any_ip: bool,
    receive_limit: usize,
    has_link_owed: bool,
    needs_link_drain: bool,
    needs_ip_drain: bool,
    tcp_first: bool,
    lower_wake: u64,
    next_poll_ms: Option<u64>,
    poll_delay_ms: Option<u64>,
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

fn transport_reads(up: &Up, r: &mut Reads) {
    r.tcp_wake = Layer::wake(&up.tcp);
    r.udp_wake = Layer::wake(&up.udp);
    for row in 0..ROWS {
        for generation in 0..8 {
            let name = TcpName { row, generation };
            if let Some(status) = up.tcp.status(name) {
                r.tcp.push(format!("{name:?} {status:?}"));
                let (a, b) = up.tcp.readable(name);
                r.tcp_readable.push(a.len() + b.len());
            }
        }
    }
    r.udp_rx = up.udp.rows[0].rx.len;
    r.udp_tx = up.udp.rows[0].tx.len;
    r.udp_send_error = format!("{:?}", up.udp.send_error);
    r.udp_chosen = up.udp.chosen;
    r.udp_deferred_at = up.udp.deferred_at;
}

fn fused_reads(s: &Stack, up: &Up, raw: u64) -> Reads {
    let wake = Layer::wake(&up.tcp).min(Layer::wake(&up.udp));
    let mut r = Reads {
        last_now: s.last_now(),
        config_gen: s.config_gen(),
        sources: s.sources(),
        addresses: s.addresses(),
        sizes: s.sizes(),
        link_mtu: s.link_mtu(),
        path_mtu: destinations().iter().map(|d| s.path_mtu(d)).collect(),
        reassembly_timeout_ms: s.reassembly_timeout_ms(),
        any_ip: s.any_ip(),
        receive_limit: s.receive_limit(),
        has_link_owed: s.has_link_owed(),
        needs_link_drain: s.needs_link_drain(),
        needs_ip_drain: s.needs_ip_drain(),
        tcp_first: s.tcp_first(),
        lower_wake: s.lower_wake(),
        next_poll_ms: s.next_poll_ms(raw, wake),
        poll_delay_ms: s.poll_delay_ms(raw, wake),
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
    transport_reads(up, &mut r);
    r
}

fn layered_reads(l: &Layers, up: &Up, raw: u64) -> Reads {
    let wake = Layer::wake(&up.tcp).min(Layer::wake(&up.udp));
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
        link_mtu: (
            host.payload_max.0 + fictionet_layer_ip::HEADER4 as u32,
            host.payload_max.1 + fictionet_layer_ip::HEADER6 as u32,
        ),
        path_mtu: destinations().iter().map(|d| l.path_mtu(d)).collect(),
        reassembly_timeout_ms: host.config.reassembly_timeout_ms,
        any_ip: host.config.any_ip,
        receive_limit: l.link.receive_limit(),
        has_link_owed: l.link.owed_len > 0,
        needs_link_drain: (l.link.owed_len > 0) | (l.last_now >= l.link_due()),
        needs_ip_drain: l.needs_ip_drain(),
        tcp_first: l.tcp_first,
        lower_wake: l.lower_wake(),
        next_poll_ms: next,
        poll_delay_ms: next.map(|at| at.saturating_sub(now)),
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
        udp_tx: 0,
        udp_send_error: String::new(),
        udp_chosen: 0,
        udp_deferred_at: 0,
    };
    transport_reads(up, &mut r);
    r
}

// ---------------------------------------------------------------------
// One interface twice: fused and layered.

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
    retries: u64,
    drains: u64,
    fast_eth: u64,
    short_eth: u64,
    deliver_ip: u64,
}

struct Twin {
    fused: Stack,
    fused_up: Up,
    layers: Layers,
    layers_up: Up,
    ethernet: bool,
    raw: u64,
    counts: Counts,
    tag: String,
}

impl Twin {
    fn new(medium: LinkMedium, last: u8, mtu: usize, ipv6: bool, start: u64) -> Self {
        let mut fused = <Stack>::new(medium, mac(last), mtu, sources(last), start).unwrap();
        let mut layers = Layers::new(medium, mac(last), mtu, sources(last), start);
        let (a4, a6, n6) = addresses(last, ipv6);
        assert!(fused.configure(&a4, 1, &a6, n6, &routing()));
        assert!(layers.configure(&a4, 1, &a6, n6, &routing()));
        let twin = Self {
            fused,
            fused_up: Transports::new(tcp(last), udp(last, mtu), mtu as u32),
            layers,
            layers_up: Transports::new(tcp(last), udp(last, mtu), mtu as u32),
            ethernet: matches!(medium, LinkMedium::Ethernet),
            raw: start,
            counts: Counts::default(),
            tag: String::new(),
        };
        twin.same("configure");
        twin
    }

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
                match self.tcp(&mut out) {
                    Step::None => self.udp(&mut out),
                    step => step,
                }
            } else {
                match self.udp(&mut out) {
                    Step::None => self.tcp(&mut out),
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

    fn tcp(&mut self, out: &mut Vec<Vec<u8>>) -> Step {
        let b = self.layers.prepare_tcp(&mut self.layers_up.tcp);
        let sb = match &b {
            Ok(p) => Step::Emit {
                hdr_len: p.hdr_len,
                total: p.total,
                frame_len: if self.ethernet { p.frame_len } else { p.total },
            },
            Err(s) => *s,
        };
        if self.ethernet {
            let a = self.fused.prepare_tcp_eth(&mut self.fused_up.tcp);
            let sa = match a {
                TcpEthStep::None => Step::None,
                TcpEthStep::Retry => Step::Retry,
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
                    .emit_tcp_eth(&mut self.fused_up.tcp, &pa, &mut fa);
                self.layers.emit_tcp(&mut self.layers_up.tcp, &pb, &mut fb);
                self.frames(fa, fb, "emit_tcp_eth", out);
                self.count("emit_tcp_eth");
            }
        } else {
            let a = self.fused.prepare_tcp_ip(&mut self.fused_up.tcp);
            let sa = match a {
                TcpIpStep::None => Step::None,
                TcpIpStep::Retry => Step::Retry,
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
                self.fused.emit_tcp_ip(&mut self.fused_up.tcp, &pa, &mut fa);
                self.layers.emit_tcp(&mut self.layers_up.tcp, &pb, &mut fb);
                self.frames(fa, fb, "emit_tcp_ip", out);
                self.count("emit_tcp_ip");
            }
        }
        sb
    }

    fn udp(&mut self, out: &mut Vec<Vec<u8>>) -> Step {
        let b = self.layers.prepare_udp(&mut self.layers_up.udp);
        let sb = match &b {
            Ok(p) => Step::Emit {
                hdr_len: p.hdr_len,
                total: p.total,
                frame_len: if self.ethernet { p.frame_len } else { p.total },
            },
            Err(s) => *s,
        };
        if self.ethernet {
            let a = self.fused.prepare_udp_eth(&mut self.fused_up.udp);
            let sa = match a {
                UdpEthStep::None => Step::None,
                UdpEthStep::Retry => Step::Retry,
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
                    .emit_udp_eth(&mut self.fused_up.udp, &pa, &mut fa);
                self.layers.emit_udp(&mut self.layers_up.udp, &pb, &mut fb);
                self.frames(fa, fb, "emit_udp_eth", out);
                self.count("emit_udp_eth");
            }
        } else {
            let a = self.fused.prepare_udp_ip(&mut self.fused_up.udp);
            let sa = match a {
                UdpIpStep::None => Step::None,
                UdpIpStep::Retry => Step::Retry,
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
                self.fused.emit_udp_ip(&mut self.fused_up.udp, &pa, &mut fa);
                self.layers.emit_udp(&mut self.layers_up.udp, &pb, &mut fb);
                self.frames(fa, fb, "emit_udp_ip", out);
                self.count("emit_udp_ip");
            }
        }
        sb
    }

    /// The same API call on both copies' transports (`tcpCall`,
    /// `udpCall`), which must answer the same.
    fn api<T: std::fmt::Debug + PartialEq>(&mut self, call: impl Fn(&mut Up, u64) -> T) -> T {
        let now = self.fused.last_now();
        let a = call(&mut self.fused_up, now);
        let b = call(&mut self.layers_up, now);
        assert_eq!(a, b, "{}: API call answered differently", self.tag);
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
    stack: Stack,
    up: Up,
}

impl Peer {
    fn new(medium: LinkMedium, last: u8, mtu: usize, ipv6: bool, start: u64) -> Self {
        let mut stack = <Stack>::new(medium, mac(last), mtu, sources(last), start).unwrap();
        let (a4, a6, n6) = addresses(last, ipv6);
        assert!(stack.configure(&a4, 1, &a6, n6, &routing()));
        Self {
            stack,
            up: Transports::new(tcp(last), udp(last, mtu), mtu as u32),
        }
    }

    fn poll(&mut self, raw: u64) -> Vec<Vec<u8>> {
        egress::poll(&mut self.stack, &mut self.up, raw, 0)
    }

    fn deliver(&mut self, frame: &[u8]) {
        self.stack.deliver_frame(&mut self.up, frame);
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
            .filter(|n| self.a.fused_up.tcp.status(*n).is_some())
            .collect()
    }

    fn random_action(&mut self) {
        let ipv6 = self.shape.ipv6 && self.shape.mtu >= 1280;
        match self.rng.below(18) {
            16 | 17 => {
                // TCP's reports pulled by the user, as `net`'s sockets do.
                let _ = self.a.api(|up, now| {
                    let mut seen = 0u32;
                    while let Pulled::Up(_) = Takes::pull(&mut up.tcp, now) {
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
                let answer = self.a.api(move |up, now| {
                    up.tcp.host_call(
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
                let answer = self.a.api(move |up, now| {
                    up.tcp.host_call(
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
                    let _ = self.a.api(move |up, now| {
                        let Some((first, _)) = up.tcp.send_room(name) else {
                            return None;
                        };
                        let n = len.min(first.len());
                        first[..n].fill(fill);
                        if n == 0 {
                            return None;
                        }
                        Some(up.tcp.host_call(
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
                    let _ = self.a.api(move |up, now| {
                        let (x, y) = up.tcp.readable(name);
                        let n = x.len() + y.len();
                        if n == 0 {
                            return None;
                        }
                        Some(
                            up.tcp
                                .host_call(now, TcpHostCall::ReceiveRead { name, count: n }),
                        )
                    });
                }
            }
            7 => {
                // CLOSE or ABORT.
                let names = self.established_a();
                if let Some(&name) = names.get(self.rng.below(names.len().max(1) as u64) as usize) {
                    let abort = self.rng.chance(30);
                    let _ = self.a.api(move |up, now| {
                        up.tcp.host_call(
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
                let _ = self.a.api(move |up, now| {
                    let mut scratch = [0u8; 16];
                    up.udp
                        .call(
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
                let _ = self.a.api(|up, now| {
                    let mut scratch = [0u8; 2048];
                    up.udp
                        .call(now, ToUdp::Receive(0), &mut scratch)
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
                let _ = self.b.up.udp.call(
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
                    if let Some((first, _)) = self.b.up.tcp.send_room(name) {
                        let n = first.len().min(1 + self.rng.below(2000) as usize);
                        if n > 0 {
                            first[..n].fill(0x55);
                            let _ = self.b.up.tcp.host_call(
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
                    let (x, y) = self.b.up.tcp.readable(name);
                    let n = x.len() + y.len();
                    if n > 0 {
                        let _ = self
                            .b
                            .up
                            .tcp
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
            if self.names_b[row].is_some_and(|n| self.b.up.tcp.status(n).is_some()) {
                continue;
            }
            if let TcpHostAnswer::Named(name) = self.b.up.tcp.host_call(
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
        self.listen_b();
        self.settle(50);
        for step in 0..steps {
            if self.shape.unplug && step % 120 == 40 {
                self.unplugged = true;
            }
            if self.shape.unplug && step % 120 == 100 {
                self.unplugged = false;
            }
            while let Pulled::Up(_) = Takes::pull(&mut self.b.up.tcp, self.now) {}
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

fn run_case(shape: Shape, seeds: u64, steps: usize) -> Counts {
    let mut total = Counts::default();
    for seed in 0..seeds {
        let mut w = World::new(shape, seed);
        w.run(steps);
        let c = &w.a.counts;
        for (k, v) in &c.seen {
            *total.seen.entry(k.clone()).or_default() += v;
        }
        total.calls += c.calls;
        total.frames_out += c.frames_out;
        total.frames_in += c.frames_in;
        total.octets_out += c.octets_out;
        total.emits += c.emits;
        total.retries += c.retries;
        total.drains += c.drains;
        total.fast_eth += c.fast_eth;
        total.short_eth += c.short_eth;
        total.deliver_ip += c.deliver_ip;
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
    let mut w = World::new(shape, 0);
    w.settle(50);
    let send = |w: &mut World| {
        let _ = w.a.api(|up, now| {
            let mut scratch = [0u8; 16];
            up.udp
                .call(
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
fn bare_ip_without_ipv6() -> World {
    let shape = Shape {
        medium: LinkMedium::Ip,
        mtu: 1000,
        ipv6: true,
        drop: 0,
        cut: 0,
        unplug: false,
    };
    let mut w = World::new(shape, 0);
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
    let _ = w.a.api(|up, now| {
        let mut scratch = [0u8; 16];
        up.udp
            .call(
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
    let _ = w.a.api(|up, now| {
        up.tcp.host_call(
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
