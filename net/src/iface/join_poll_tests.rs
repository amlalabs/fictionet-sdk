//! `Interface::poll` against core's join over the same layers.
//!
//! Node `a` is two copies of one interface given the same inputs:
//!
//! * `glue`: an [`Interface`] and its [`SocketSet`], driven only through
//!   `Interface::poll`, `Interface::poll_at` and the sockets' API, on a
//!   device that hands out a given number of transmit tokens a poll;
//! * `join`: the same link, IP, TCP host and UDP layer in core's
//!   `Chain<Chain<Link, Ip>, Pair<Tcp, Udp>>`, driven only through the
//!   join's calls, as an interface built on it would: the sockets'
//!   configuration copied from IP when it changes (what `sync_sockets_slow`
//!   does), `pull` until nothing, `arrive` and `pull` for each frame
//!   received, then `prepare` and `emit` while the device takes frames.
//!   A transport refusal or deferral also advances egress within the poll.
//!   The user's calls are the host calls the sockets' API makes (TCP's
//!   `host_call`, `write_send_at`, `read_recv_at`, `close_at`,
//!   `abort_at`) and the UDP socket's own `send_slice` and `recv_slice`.
//!
//! The TCP host and the UDP socket of `join` live in memory of the same
//! types as `glue`'s: TCP's rows in a socket set's storage laid out as
//! `glue`'s, keyed with the interface's key, UDP's socket in a storage of
//! its own. A peer `b`, a plain interface, answers over a wire that drops
//! frames when a shape says so.
//!
//! After every poll both copies must have written the same frames, give
//! the same `poll_at`, and answer the same to every read of layer state.

extern crate std;

use std::cell::RefCell;
use std::collections::{BTreeMap, VecDeque};
use std::format;
use std::rc::Rc;
use std::string::String;
use std::vec;
use std::vec::Vec;

use fictionet_core::layer::{
    Chain, Header, Holds, Layer, Pair, Pulled, Sending, Takes, Turn, prepare_through,
};
use fictionet_interface_frames::Wire;
use fictionet_interface_packets::{Address4Request, AddressRequest};
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall, TcpName};
use fictionet_layer_ip::{
    ADDRESSES as IP_ADDRESSES, Arenas as IpArenas, Cidr4, Cidr6, Config as IpConfig, FREE, Ip,
    Limits as IpLimits, NO_CIDR4, NO_CIDR6, NO_MESSAGE, NO_PMTU4, NO_PMTU6, NO_ROUTE4, NO_ROUTE6,
    PMTU4_SLOTS, PMTU6_SLOTS, QUEUE, ROUTES as IP_ROUTES, SLOTS,
};
use fictionet_layer_link::{
    Arenas as LinkArenas, Arrays as LinkArrays, Config as LinkConfig, Link,
};
use fictionet_stack::{IFACE_MAX_ADDR_COUNT as STACK_ADDRS, IpArena, Routing, config_gen_hash};

use super::*;
use crate::phy::{DeviceCapabilities, Medium};
use crate::socket::tcp::{Host as TcpHost, host_on};
use crate::socket::{tcp, udp};
use crate::wire::{EthernetAddress, IpEndpoint};

type IpL = Ip<IpArena<STANDARD_REASSEMBLY, STANDARD_MESSAGES>>;
type JUdp<'a> = Udp<JoinUdp<'a>>;
type Join<'a> = Chain<Chain<Link<LinkArrays>, IpL>, Pair<TcpHost<'static>, JUdp<'a>>>;

/// Observes whether core's prepare took a transport step without emitting
/// a frame. The single-step join still owns the header and pending frame.
struct JoinEgress<'b, 'a> {
    pair: &'b mut Pair<TcpHost<'static>, JUdp<'a>>,
    retried: bool,
    recheck_udp: bool,
}

impl<'a> Layer for JoinEgress<'_, 'a> {
    type Request = <Pair<TcpHost<'static>, JUdp<'a>> as Layer>::Request;
    type Requested = <Pair<TcpHost<'static>, JUdp<'a>> as Layer>::Requested;
    type Unsendable = <Pair<TcpHost<'static>, JUdp<'a>> as Layer>::Unsendable;

    fn header(&mut self, request: &Self::Request) -> Sending<Self::Requested, Self::Unsendable> {
        self.pair.header(request)
    }

    fn want(&mut self, now: u64, request: &Self::Request) {
        self.pair.want(now, request);
    }

    fn prepare(&mut self, now: u64) -> Option<Header<Self::Requested>> {
        if core::mem::take(&mut self.recheck_udp) {
            while !matches!(self.pair.second.pull(now), Pulled::Nothing) {}
        }
        self.pair.prepare(now)
    }

    fn emit(&mut self, now: u64, out: &mut [u8]) {
        self.pair.emit(now, out);
    }

    fn unsent(&mut self, now: u64, why: Self::Unsendable) {
        self.retried = true;
        self.recheck_udp = matches!(self.pair.turn, Turn::Second);
        self.pair.unsent(now, why);
    }

    fn deferred(&mut self, now: u64) {
        self.retried = true;
        self.recheck_udp = matches!(self.pair.turn, Turn::Second);
        self.pair.deferred(now);
    }

    fn waiting_for_v6(&mut self, resolution: u64) {
        self.pair.waiting_for_v6(resolution);
    }

    fn wrap(&mut self, now: u64, request: &Self::Request, out: &mut [u8]) {
        self.pair.wrap(now, request, out);
    }

    fn wake(&self) -> u64 {
        self.pair.wake()
    }
}

struct JoinUdp<'a>(core::marker::PhantomData<&'a mut ()>);

impl<'a> UdpMemory for JoinUdp<'a> {
    type Meta = ManagedSlice<'static, Meta>;
    type Payload = ManagedSlice<'static, u8>;
    type Rows = UdpRowsMut<'a, 'static, false>;
    type Addresses = UdpAddresses;
    const BOOTSTRAP: Bootstrap = bootstrap_of(false);
}

const TCP_SOCKETS: usize = 2;
const UDP_PORT: u16 = 5000;
const BUF: usize = 4096;

// ---------------------------------------------------------------------
// The device.

#[derive(Default)]
struct Wireq {
    rx: VecDeque<Vec<u8>>,
    tx: Vec<Vec<u8>>,
    tokens: usize,
}

type Shared = Rc<RefCell<Wireq>>;

struct Dev {
    medium: Medium,
    q: Shared,
    /// The frame lent to the interface, received or to send.
    frame: Vec<u8>,
}

impl Device for Dev {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.frame = self.q.borrow_mut().rx.pop_front()?;
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        let mut q = self.q.borrow_mut();
        if q.tokens == 0 {
            return None;
        }
        q.tokens -= 1;
        self.frame = vec![0xa5; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        let frame = core::mem::take(&mut self.frame);
        self.q.borrow_mut().tx.push(frame);
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: self.medium,
            max_transmission_unit: match self.medium {
                Medium::Ethernet => 1514,
                Medium::Ip => 1500,
            },
            ..DeviceCapabilities::default()
        }
    }
}

const fn hardware(medium: Medium, last: u8) -> HardwareAddress {
    match medium {
        Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last])),
        Medium::Ip => HardwareAddress::Ip,
    }
}

const fn v4(last: u8) -> Ipv4Address {
    Ipv4Address::new(10, 0, 0, last)
}

fn v6(last: u8) -> Ipv6Address {
    Ipv6Address::from_bits(0xfd00_0000_0000_0000_0000_0000_0000_0000 | u128::from(last))
}

fn tcp_socket() -> tcp::Socket<'static> {
    tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0u8; BUF]),
        tcp::SocketBuffer::new(vec![0u8; BUF]),
    )
}

fn udp_socket() -> udp::Socket<'static> {
    let mut s = udp::Socket::new(
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0u8; 4096]),
        udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0u8; 4096]),
    );
    s.bind(UDP_PORT).unwrap();
    s
}

/// A set of `TCP_SOCKETS` TCP sockets and one UDP socket; their handles.
fn socket_set() -> (SocketSet<'static>, Vec<SocketHandle>, SocketHandle) {
    let mut set = SocketSet::new(vec![]);
    let tcp: Vec<SocketHandle> = (0..TCP_SOCKETS).map(|_| set.add(tcp_socket())).collect();
    let udp = set.add(udp_socket());
    (set, tcp, udp)
}

fn iface(medium: Medium, last: u8, ipv6: bool, q: &Shared) -> (Interface, Dev) {
    let mut dev = Dev {
        medium,
        q: q.clone(),
        frame: Vec::new(),
    };
    let mut iface = Interface::new(
        Config::for_test(hardware(medium, last), u64::from(last)),
        &mut dev,
        Instant::from_millis(0),
    );
    iface.update_ip_addrs(|a| {
        a.push(IpCidr::new(IpAddress::Ipv4(v4(last)), 24)).unwrap();
        if ipv6 {
            a.push(IpCidr::new(IpAddress::Ipv6(v6(last)), 64)).unwrap();
        }
    });
    (iface, dev)
}

// ---------------------------------------------------------------------
// The join's side.

const fn rotl64(x: u64, bits: u32) -> u64 {
    x.rotate_left(bits)
}

fn addresses_hash(a: &UdpAddresses) -> u64 {
    let mut h = 0u64;
    for at in 0..a.v4.len() {
        h = rotl64(h, 13)
            ^ u64::from(a.v4[at])
            ^ rotl64(a.v6[at] as u64, 29)
            ^ rotl64((a.v6[at] >> 64) as u64, 47);
    }
    h ^ u64::from(a.any_ip)
}

/// What the sockets are configured with, as `Stack::copied` computes it
/// from IP.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Copied {
    sources: (u32, u128),
    addresses: UdpAddresses,
    sizes: (usize, usize),
    config_gen: u64,
}

fn copied(link: &Link<LinkArrays>, ip: &IpL) -> Copied {
    let host = &ip.host;
    let sources = (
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
    let mut addresses = UdpAddresses::NONE;
    for at in 0..addresses.v4.len() {
        if at < host.v4_len {
            addresses.v4[at] = host.v4[at].address;
        }
        if at < host.v6_len {
            addresses.v6[at] = host.v6[at].address;
        }
    }
    addresses.any_ip = host.config.any_ip;
    let mtu = host.config.mtu;
    let sizes = (
        mtu.saturating_sub(fictionet_layer_ip::HEADER4),
        if link.ipv6_disabled() {
            0
        } else {
            mtu.saturating_sub(fictionet_layer_ip::HEADER6)
        },
    );
    let base = config_gen_hash(sources.0, sources.1, sizes.0, sizes.1);
    let gw4 = u64::from(host.config.gateway4);
    let gw6 = host.config.gateway6;
    let extra = rotl64(gw4, 11)
        ^ rotl64(gw6 as u64, 23)
        ^ rotl64((gw6 >> 64) as u64, 41)
        ^ rotl64(host.configured6().changes, 7)
        ^ addresses_hash(&addresses);
    Copied {
        sources,
        addresses,
        sizes,
        config_gen: ((base ^ extra) | 1) & !fictionet_stack::AUX_GEN_BIT,
    }
}

/// `Stack::configure`'s calls on the join's link and IP.
#[allow(clippy::too_many_arguments)]
fn configure_layers(
    link: &mut Link<LinkArrays>,
    ip: &mut IpL,
    now: u64,
    addrs4: &[Cidr4; STACK_ADDRS],
    len4: usize,
    addrs6: &[Cidr6; STACK_ADDRS],
    len6: usize,
    routing: &Routing,
) {
    let len4 = len4.min(STACK_ADDRS);
    let len6 = len6.min(STACK_ADDRS);
    assert!(IpL::addrs_valid(&addrs4[..len4], &addrs6[..len6]));
    ip.host.v4_len = 0;
    while link.addresses_len > 0 {
        let held = link.addresses[0];
        link.address4(Address4Request::Withdraw(held));
    }
    let mut broadcasts = Vec::new();
    for cidr in &addrs4[..len4] {
        let added = ip.host.add4(*cidr);
        if added && cidr.prefix < 31 && broadcasts.len() < LinkConfig::DEFAULT.addresses {
            broadcasts.push(cidr.address | !fictionet_layer_ip::mask4(cidr.prefix));
        }
        link.address4(Address4Request::Install(cidr.address));
    }
    link.set_ipv4_broadcasts(&broadcasts);
    for cidr in &addrs6[..len6] {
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
    let mut at = 0;
    while at < link.nd.own_len {
        let held = link.nd.own[at].address;
        if addrs6[..len6].iter().any(|c| c.address == held) {
            at += 1;
        } else {
            link.request(now, AddressRequest::Withdraw(held));
        }
    }
    ip.host.config.gateway4 = routing.gateway4;
    ip.host.clear_routes4();
    for r in &routing.routes4[..routing.routes4_len.min(routing.routes4.len())] {
        let _ = ip.host.add_route4(*r);
    }
    ip.host.clear_routes6();
    for r in &routing.routes6[..routing.routes6_len.min(routing.routes6.len())] {
        let _ = ip.host.add_route6(*r);
    }
    ip.configured();
    ip.configure6(now, &addrs6[..len6], routing.gateway6);
}

/// The link and IP as `Interface::new` builds them, then its configure.
fn join_lower(g: &Interface, medium: Medium, last: u8) -> (Link<LinkArrays>, IpL) {
    let (lmedium, address) = match medium {
        Medium::Ethernet => (LinkMedium::Ethernet, [2, 0, 0, 0, 0, last]),
        Medium::Ip => (LinkMedium::Ip, [0; 6]),
    };
    let mtu = g.inner.device_ip_mtu as usize;
    let config = Config::for_test(hardware(medium, last), u64::from(last));
    let mut link = Link::new(
        &LinkConfig::DEFAULT,
        LinkArenas::arrays(),
        lmedium,
        address,
        config.link_sources,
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
    let mut ip: IpL = Ip::new(IpConfig::new(mtu), &limits, arenas).unwrap();
    link.set_receive_limit(config.receive_limit);
    ip.host.config.loopback = false;
    link.advance(0);
    configure_layers(
        &mut link,
        &mut ip,
        0,
        &[NO_CIDR4; STACK_ADDRS],
        0,
        &[NO_CIDR6; STACK_ADDRS],
        0,
        &Routing::NONE,
    );
    let (a4, n4, a6, n6) = g.inner.addrs.split_cidrs();
    let routing = g.inner.routes.routing(&g.inner.addrs);
    configure_layers(&mut link, &mut ip, 0, &a4, n4, &a6, n6, &routing);
    (link, ip)
}

/// The join and what an interface built on it keeps.
struct JoinSide<'a> {
    lower: Option<(Link<LinkArrays>, IpL)>,
    join: Option<Join<'a>>,
    rows: Option<&'a mut [SocketStorage<'static>]>,
    /// The set whose host the join's TCP is, keyed at the first poll.
    set: Option<SocketSet<'static>>,
    last_now: u64,
    synced: Option<u64>,
    device_ip_mtu: u32,
    tcp_key: [u8; 32],
    cookie_key: Option<[u8; 32]>,
}

impl<'a> JoinSide<'a> {
    fn new(
        g: &Interface,
        medium: Medium,
        last: u8,
        rows: &'a mut [SocketStorage<'static>],
    ) -> Self {
        let (set, _, _) = socket_set();
        Self {
            lower: Some(join_lower(g, medium, last)),
            join: None,
            rows: Some(rows),
            set: Some(set),
            last_now: 0,
            synced: None,
            device_ip_mtu: g.inner.device_ip_mtu,
            tcp_key: g.inner.tcp_key,
            cookie_key: g.inner.cookie_key,
        }
    }

    const fn j(&mut self) -> &mut Join<'a> {
        self.join.as_mut().unwrap()
    }

    /// The first poll: the set's host is keyed, as `sync_sockets_slow`
    /// keys `glue`'s, and the join is made.
    fn make(&mut self) {
        let mut set = self.set.take().unwrap();
        set.tcp.key(self.tcp_key, self.cookie_key);
        let host = core::mem::replace(
            &mut set.tcp.host,
            host_on(ManagedSlice::Borrowed(&mut []), [0; 32]),
        );
        let slots = self.rows.take().unwrap();
        slots[0].socket = Some(Socket::Udp(udp_socket()));
        let state = UdpState::new();
        let udp: JUdp<'a> = Udp {
            rows: UdpRowsMut(slots),
            addresses: UdpAddresses::NONE,
            turn: state.turn,
            chosen: state.chosen,
            source4: state.source4,
            source6: state.source6,
            size4_max: state.size4_max,
            size6_max: state.size6_max,
            send_error: state.send_error,
            send_error_at: state.send_error_at,
            ephemeral_key: [0; 32],
            ephemeral_binds: state.ephemeral_binds,
            deferred_at: state.deferred_at,
            bootstrap: fictionet_layer_udp::BootstrapMode::configured(),
            too_big: None,
        };
        let (link, ip) = self.lower.take().unwrap();
        self.join = Some(Chain::new(
            Chain::new(link, ip),
            Pair::new(
                host,
                fictionet_layer_tcp::PROTOCOL,
                udp,
                fictionet_layer_udp::PROTOCOL,
            ),
        ));
    }

    const fn link(&self) -> &Link<LinkArrays> {
        &self.join.as_ref().unwrap().lower.lower
    }

    const fn ip(&self) -> &IpL {
        &self.join.as_ref().unwrap().lower.upper
    }

    /// `sync_sockets_slow` on the join's transports: UDP's sources,
    /// addresses and sizes from IP, its socket checked, TCP's device MTU,
    /// and both told they may send what waited.
    fn sync(&mut self) {
        let now = self.last_now;
        let c = copied(self.link(), self.ip());
        let mtu = self.device_ip_mtu;
        let j = self.j();
        let udp = &mut j.upper.second;
        udp.source4 = c.sources.0;
        udp.source6 = c.sources.1;
        udp.addresses = c.addresses;
        while udp.send_error.is_some() {
            let _ = udp.pull(now);
        }
        udp.set_sizes(c.sizes.0, c.sizes.1);
        while udp.send_error.is_some() {
            let _ = udp.pull(now);
        }
        let mut state = UdpState::new();
        state.source4 = c.sources.0;
        state.source6 = c.sources.1;
        state.size4_max = c.sizes.0;
        state.size6_max = c.sizes.1;
        let addresses = c.addresses;
        if let Some(Socket::Udp(s)) = &mut udp.rows.0[0].socket {
            state.sync_socket(s, &addresses);
        }
        let tcp = &mut j.upper.first;
        tcp.set_device_mtu(mtu);
        tcp.unblocked();
        if j.upper.second.deferred_at != u64::MAX {
            j.upper.second.unblocked();
        }
        self.synced = Some(c.config_gen);
    }

    fn sync_if_changed(&mut self) {
        let c = copied(self.link(), self.ip());
        if self.synced != Some(c.config_gen) {
            self.sync();
        }
    }

    fn pulls(&mut self) {
        let now = self.last_now;
        for _ in 0..1024 {
            if matches!(Takes::pull(self.j(), now), Pulled::Nothing) {
                return;
            }
        }
        panic!("the join's pull never answered Nothing");
    }

    /// One poll of an interface built on the join: the frames it wrote.
    fn poll(&mut self, raw: u64, frames: &[Vec<u8>], tokens: usize) -> Vec<Vec<u8>> {
        if raw > self.last_now {
            self.last_now = raw;
        }
        let now = self.last_now;
        if self.join.is_none() {
            self.make();
        }
        self.sync_if_changed();
        self.pulls();
        self.sync_if_changed();
        for f in frames {
            let j = self.j();
            if let Arrival::Held = Takes::arrive(j, now, Wire { bytes: &f[..] }) {
                Holds::release(j, now, None);
            }
            self.pulls();
        }
        if !frames.is_empty() {
            self.sync_if_changed();
        }
        let mut out = Vec::new();
        let mut tokens = tokens;
        let join = self.j();
        let mut egress = JoinEgress {
            pair: &mut join.upper,
            retried: false,
            recheck_udp: false,
        };
        for _ in 0..1024 {
            egress.retried = false;
            let Some(h) = prepare_through(&mut join.lower, &mut egress, &mut join.pending, now)
            else {
                if egress.retried {
                    continue;
                }
                return out;
            };
            if tokens == 0 {
                return out;
            }
            tokens -= 1;
            let mut frame = vec![0xa5; h.len];
            fictionet_core::layer::emit_through(
                &mut join.lower,
                &mut egress,
                &mut join.pending,
                now,
                &mut frame,
            );
            out.push(frame);
        }
        panic!("the join's prepare never answered None");
    }
}

// ---------------------------------------------------------------------
// The reads.

#[derive(Debug, PartialEq, Eq)]
struct Reads {
    poll_at: Option<u64>,
    lower_wake: u64,
    link_mtu: (u32, u32),
    path_mtu: Vec<u32>,
    tcp_wake: u64,
    tcp: Vec<String>,
    udp_wake: u64,
    udp_send_error: String,
    udp_deferred_at: u64,
    udp_tx: usize,
    udp_rx: usize,
}

fn destinations() -> [Address; 4] {
    [
        Address::v4(u32::from_be_bytes([10, 0, 0, 2])),
        Address::v4(u32::from_be_bytes([10, 0, 0, 9])),
        Address::v6(v6(2).to_bits()),
        Address::v6(0x2001_0db8 << 96 | 9),
    ]
}

fn path_mtu(ip: &IpL, d: &Address) -> u32 {
    match d {
        Address::V4(b) => {
            ip.host.payload_max4(u32::from_be_bytes(*b)) + fictionet_layer_ip::HEADER4 as u32
        }
        Address::V6(b) => {
            ip.host.payload_max6(u128::from_be_bytes(*b)) + fictionet_layer_ip::HEADER6 as u32
        }
    }
}

fn tcp_rows<M: fictionet_layer_tcp::Memory>(tcp: &fictionet_layer_tcp::Tcp<M>) -> Vec<String> {
    let mut out = Vec::new();
    for row in 0..=TCP_SOCKETS {
        for generation in 0..16 {
            let name = TcpName { row, generation };
            if let Some(status) = tcp.status(name) {
                let (a, b) = tcp.readable(name);
                out.push(format!(
                    "{name:?} {status:?} readable {}",
                    a.len() + b.len()
                ));
            }
        }
    }
    out
}

fn glue_reads(g: &mut Interface, set: &SocketSet<'static>, ts: u64) -> Reads {
    let poll_at = g
        .poll_at(Instant::from_millis(ts as i64), set)
        .map(|t| t.total_millis() as u64);
    let s = &g.stack;
    let slice = set
        .tcp
        .slots()
        .as_ref()
        .get(set.bounds.udp_start..set.bounds.udp_end)
        .unwrap_or(&[]);
    let udp = set.udp.make_ref_view::<false>(slice, &set.udp_addresses);
    let (tx, rx) = match slice.first() {
        Some(SocketStorage {
            socket: Some(Socket::Udp(u)),
        }) => (u.row.tx.len, u.row.rx.len),
        _ => (usize::MAX, usize::MAX),
    };
    Reads {
        poll_at,
        lower_wake: s.lower_wake(),
        link_mtu: s.link_mtu(),
        path_mtu: destinations().iter().map(|d| s.path_mtu(d)).collect(),
        tcp_wake: Layer::wake(&set.tcp.host),
        tcp: tcp_rows(&set.tcp.host),
        udp_wake: udp.wake(),
        udp_send_error: format!("{:?}", set.udp.send_error),
        udp_deferred_at: set.udp.deferred_at,
        udp_tx: tx,
        udp_rx: rx,
    }
}

fn join_reads(j: &JoinSide<'_>, ts: u64) -> Reads {
    let join = j.join.as_ref().unwrap();
    let link = &join.lower.lower;
    let ip = &join.lower.upper;
    let tcp = &join.upper.first;
    let udp = &join.upper.second;
    let lower_wake = Layer::wake(link).min(Layer::wake(ip));
    let transport = select_transport_wake(TCP_SOCKETS, 0, Layer::wake(tcp), 1, udp.wake());
    let now = ts.max(j.last_now);
    let at = lower_wake.min(transport);
    let poll_at = if at == u64::MAX {
        None
    } else {
        Some(at.max(now))
    };
    let (tx, rx) = match &udp.rows.0[0].socket {
        Some(Socket::Udp(u)) => (u.row.tx.len, u.row.rx.len),
        _ => (usize::MAX, usize::MAX),
    };
    Reads {
        poll_at,
        lower_wake,
        link_mtu: (
            ip.host.payload_max.0 + fictionet_layer_ip::HEADER4 as u32,
            ip.host.payload_max.1 + fictionet_layer_ip::HEADER6 as u32,
        ),
        path_mtu: destinations().iter().map(|d| path_mtu(ip, d)).collect(),
        tcp_wake: Layer::wake(tcp),
        tcp: tcp_rows(tcp),
        udp_wake: udp.wake(),
        udp_send_error: format!("{:?}", udp.send_error),
        udp_deferred_at: udp.deferred_at,
        udp_tx: tx,
        udp_rx: rx,
    }
}

// ---------------------------------------------------------------------
// The world.

/// A deterministic stream of numbers (splitmix64).
struct Rng(u64);

impl Rng {
    const fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    const fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    const fn chance(&mut self, percent: u64) -> bool {
        self.below(100) < percent
    }
}

#[derive(Clone, Copy, Debug)]
struct Shape {
    medium: Medium,
    ipv6: bool,
    drop: u64,
    /// Percent of polls whose device takes a random small number of frames.
    starve: u64,
}

#[derive(Default, Debug)]
struct Counts {
    polls: u64,
    frames: u64,
    starved_polls: u64,
    /// Polls that sent both a TCP segment and a UDP datagram.
    mixed_polls: u64,
    seen: BTreeMap<String, u64>,
}

struct World<'a> {
    shape: Shape,
    rng: Rng,
    now: u64,
    ga: Interface,
    gdev: Dev,
    gq: Shared,
    gset: SocketSet<'static>,
    gtcp: Vec<SocketHandle>,
    gudp: SocketHandle,
    ja: JoinSide<'a>,
    b: Interface,
    bdev: Dev,
    bq: Shared,
    bset: SocketSet<'static>,
    btcp: Vec<SocketHandle>,
    budp: SocketHandle,
    pending_to_a: Vec<Vec<u8>>,
    counts: Counts,
    tag: String,
}

fn kind(f: &[u8], ethernet: bool) -> String {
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
        Some(4) if ip.len() >= 21 => format!("v4 {}", ip[9]),
        Some(6) if ip.len() >= 41 => format!("v6 {}", ip[6]),
        _ => "other".into(),
    }
}

/// Opens the join row and applies the same socket settings as the interface.
fn open_join_tcp(
    host: &mut TcpHost<'static>,
    now: u64,
    call: TcpHostCall,
    mtu: u32,
    member_now: u64,
    settings: tcp::Settings,
) -> Result<(), ()> {
    host.set_device_mtu(mtu);
    let mut answer = host.host_call(now, call);
    // `Member::open_refused`: refused for want of room, the
    // host's reports are pulled and the OPEN asked again.
    if matches!(
        answer,
        TcpHostAnswer::Refused(fictionet_interface_streams::tcp::TcpError::InsufficientResources)
    ) {
        let mut pulled = false;
        while !matches!(Takes::pull(&mut *host, now), Pulled::Nothing) {
            pulled = true;
        }
        if pulled {
            answer = host.host_call(now, call);
        }
    }
    match answer {
        TcpHostAnswer::Named(name) => {
            // `Member::finish_open`: the socket's settings, as
            // `Set` calls after the OPEN.
            let o = tcp::Settings::OPENED;
            if settings.ack_delay_ms != o.ack_delay_ms {
                let _ = host.host_call(
                    member_now,
                    TcpHostCall::Set {
                        name,
                        setting: fictionet_interface_streams::tcp::TcpSetting::AckDelayMs(
                            settings.ack_delay_ms,
                        ),
                    },
                );
            }
            if settings.custom_other {
                settings.give_other(|setting| {
                    let _ = host.host_call(member_now, TcpHostCall::Set { name, setting });
                });
            }
            Ok(())
        }
        _ => Err(()),
    }
}

impl<'a> World<'a> {
    fn new(shape: Shape, seed: u64, join_rows: &'a mut [SocketStorage<'static>]) -> Self {
        let gq: Shared = Rc::default();
        let (ga, gdev) = iface(shape.medium, 1, shape.ipv6, &gq);
        let ja = JoinSide::new(&ga, shape.medium, 1, join_rows);
        let (gset, gtcp, gudp) = socket_set();
        let bq: Shared = Rc::default();
        let (b, bdev) = iface(shape.medium, 2, shape.ipv6, &bq);
        let (mut bset, btcp, budp) = socket_set();
        for h in &btcp {
            bset.get_mut::<tcp::Socket<'_>>(*h).listen(80).unwrap();
        }
        Self {
            shape,
            rng: Rng(seed.wrapping_mul(0x2545_f491_4f6c_dd1d) ^ 0x77),
            now: 1000 + seed * 3,
            ga,
            gdev,
            gq,
            gset,
            gtcp,
            gudp,
            ja,
            b,
            bdev,
            bq,
            bset,
            btcp,
            budp,
            pending_to_a: Vec::new(),
            counts: Counts::default(),
            tag: format!("{shape:?} seed {seed}"),
        }
    }

    const fn ethernet(&self) -> bool {
        matches!(self.shape.medium, Medium::Ethernet)
    }

    /// One poll of `a` on both copies, compared.
    fn poll_a(&mut self) -> Vec<Vec<u8>> {
        let frames = core::mem::take(&mut self.pending_to_a);
        let tokens = if self.rng.chance(self.shape.starve) {
            self.counts.starved_polls += 1;
            self.rng.below(3) as usize
        } else {
            usize::MAX
        };
        {
            let mut q = self.gq.borrow_mut();
            q.rx.extend(frames.iter().cloned());
            q.tokens = tokens;
        }
        let ts = self.now;
        let _ = self.ga.poll(
            Instant::from_millis(ts as i64),
            &mut self.gdev,
            &mut self.gset,
        );
        let g: Vec<Vec<u8>> = core::mem::take(&mut self.gq.borrow_mut().tx);
        let j = self.ja.poll(ts, &frames, tokens);
        if std::env::var("TRACE").is_ok() {
            std::eprintln!(
                "poll a at {ts}: in {} tokens {tokens}; glue {:?} join {:?}; glue tcp due_at? egress_due {} tcp_wake g {} j {}",
                frames.len(),
                g.iter()
                    .map(|f| kind(f, self.ethernet()))
                    .collect::<Vec<_>>(),
                j.iter()
                    .map(|f| kind(f, self.ethernet()))
                    .collect::<Vec<_>>(),
                self.gset.tcp.egress_due(ts),
                Layer::wake(&self.gset.tcp.host),
                Layer::wake(&self.ja.join.as_ref().unwrap().upper.first),
            );
        }
        if g != j {
            let gk: Vec<String> = g.iter().map(|f| kind(f, self.ethernet())).collect();
            let jk: Vec<String> = j.iter().map(|f| kind(f, self.ethernet())).collect();
            panic!(
                "DIFF frames of a poll at {ts}: {}\n    glue {gk:?}\n    join {jk:?}",
                self.tag
            );
        }
        let gr = glue_reads(&mut self.ga, &self.gset, ts);
        let jr = join_reads(&self.ja, ts);
        assert!(
            gr == jr,
            "DIFF reads after a poll at {ts}: {}\n    glue {gr:?}\n    join {jr:?}",
            self.tag
        );
        self.counts.polls += 1;
        let kinds: Vec<String> = g.iter().map(|f| kind(f, self.ethernet())).collect();
        if kinds.iter().any(|k| k.ends_with(" 6")) && kinds.iter().any(|k| k.ends_with(" 17")) {
            self.counts.mixed_polls += 1;
        }
        for f in &g {
            *self
                .counts
                .seen
                .entry(kind(f, self.ethernet()))
                .or_default() += 1;
            self.counts.frames += 1;
        }
        g
    }

    fn poll_b(&mut self) -> Vec<Vec<u8>> {
        self.bq.borrow_mut().tokens = usize::MAX;
        let _ = self.b.poll(
            Instant::from_millis(self.now as i64),
            &mut self.bdev,
            &mut self.bset,
        );
        for h in self.btcp.clone() {
            let s = self.bset.get_mut::<tcp::Socket<'_>>(h);
            if matches!(s.state(), tcp::State::Closed | tcp::State::TimeWait) {
                s.abort();
                let _ = s.listen(80);
            }
        }
        core::mem::take(&mut self.bq.borrow_mut().tx)
    }

    fn settle(&mut self, rounds: usize) {
        for round in 0..rounds {
            let from_a = self.poll_a();
            let from_b = self.poll_b();
            if from_a.is_empty() && from_b.is_empty() && round > 0 {
                let due = self
                    .ga
                    .poll_at(Instant::from_millis(self.now as i64), &self.gset)
                    .is_some_and(|t| t.total_millis() as u64 <= self.now);
                if !due {
                    return;
                }
            }
            for f in from_a {
                if !self.rng.chance(self.shape.drop) {
                    self.bq.borrow_mut().rx.push_back(f);
                }
            }
            for f in from_b {
                if !self.rng.chance(self.shape.drop) {
                    self.pending_to_a.push(f);
                }
            }
        }
    }

    /// The same user call on both copies of `a`, which must answer the same.
    fn same<T: core::fmt::Debug + PartialEq + ?Sized>(&self, call: &str, g: &T, j: &T) {
        assert!(
            g == j,
            "DIFF answer of {call}: {}\n    glue {g:?}\n    join {j:?}",
            self.tag
        );
    }

    fn connect(&mut self, i: usize) {
        if std::env::var("TRACE").is_ok() {
            std::eprintln!("connect {i} at {}", self.now);
        }
        let h = self.gtcp[i];
        let row = h.0;
        let port = 40000 + self.rng.below(2000) as u16;
        let remote: IpAddress = if self.shape.ipv6 && self.rng.chance(40) {
            IpAddress::Ipv6(v6(2))
        } else if self.rng.chance(10) {
            IpAddress::Ipv4(v4(9))
        } else {
            IpAddress::Ipv4(v4(2))
        };
        let state = self.gset.get::<tcp::Socket<'_>>(h).state();
        let member_now = self.gset.tcp.now;
        let settings = match &self.gset.tcp.slots().as_ref()[row].socket {
            Some(Socket::Tcp(s)) => s.shell().settings,
            _ => panic!("a TCP socket at {row}"),
        };
        // The OPEN the socket's `connect` asks, made on the join's host as
        // `Member::open_active` makes it.
        let open = tcp::active_open(self.ga.context(), IpEndpoint::new(remote, 80), port.into());
        let g =
            self.gset
                .get_mut::<tcp::Socket<'_>>(h)
                .connect(self.ga.context(), (remote, 80), port);
        let j = match open {
            Ok(tcp::Open::Active {
                local,
                local_port,
                remote,
                remote_port,
                now,
                mtu,
                ..
            }) if matches!(
                state,
                tcp::State::Closed | tcp::State::Listen | tcp::State::TimeWait
            ) =>
            {
                let host = &mut self.ja.j().upper.first;
                if matches!(state, tcp::State::TimeWait | tcp::State::Listen) {
                    let _ = host.abort_at(member_now, row);
                }
                let call = TcpHostCall::OpenActive {
                    row,
                    local_address: local,
                    local_port,
                    remote_address: remote,
                    remote_port,
                };
                open_join_tcp(host, now, call, mtu, member_now, settings)
            }
            _ => Err(()),
        };
        self.same("connect", &g.is_ok(), &j.is_ok());
    }

    fn send(&mut self, i: usize) {
        let h = self.gtcp[i];
        let len = 1 + self.rng.below(3000) as usize;
        let data = vec![self.rng.below(256) as u8; len];
        let g = self.gset.get_mut::<tcp::Socket<'_>>(h).send_slice(&data);
        let j = self.ja.j().upper.first.write_send_at(h.0, &data);
        self.same("send_slice", &g.ok(), &j.ok());
    }

    fn recv(&mut self, index: usize) {
        let handle = self.gtcp[index];
        let mut glue_bytes = vec![0u8; 2000];
        let mut join_bytes = vec![0u8; 2000];
        let glue = self
            .gset
            .get_mut::<tcp::Socket<'_>>(handle)
            .recv_slice(&mut glue_bytes);
        let join = self
            .ja
            .j()
            .upper
            .first
            .read_recv_at(handle.0, &mut join_bytes);
        let glue = glue.ok();
        let join = join.ok().map(|(count, _)| count);
        self.same("recv_slice", &glue, &join);
        if let Some(count) = glue {
            self.same(
                "recv_slice octets",
                &glue_bytes[..count],
                &join_bytes[..count],
            );
        }
    }

    fn close(&mut self, i: usize, abort: bool) {
        let h = self.gtcp[i];
        let now = self.gset.tcp.now;
        if abort {
            self.gset.get_mut::<tcp::Socket<'_>>(h).abort();
            let _ = self.ja.j().upper.first.abort_at(now, h.0);
        } else {
            self.gset.get_mut::<tcp::Socket<'_>>(h).close();
            let _ = self.ja.j().upper.first.close_at(now, h.0);
        }
    }

    fn udp_send(&mut self) {
        let to: IpEndpoint = match self.rng.below(4) {
            0 if self.shape.ipv6 => (IpAddress::Ipv6(v6(2)), UDP_PORT).into(),
            1 => (IpAddress::Ipv4(v4(9)), UDP_PORT).into(),
            2 => (IpAddress::Ipv4(v4(2)), 9).into(),
            _ => (IpAddress::Ipv4(v4(2)), UDP_PORT).into(),
        };
        let len = if self.rng.chance(20) {
            1400 + self.rng.below(200) as usize
        } else {
            1 + self.rng.below(500) as usize
        };
        let data = vec![0x33; len];
        let g = self
            .gset
            .get_mut::<udp::Socket<'_>>(self.gudp)
            .send_slice(&data, to);
        let j = match &mut self.ja.j().upper.second.rows.0[0].socket {
            Some(Socket::Udp(s)) => s.send_slice(&data, to),
            _ => panic!("the join's UDP socket"),
        };
        self.same("udp send_slice", &g.is_ok(), &j.is_ok());
    }

    fn udp_recv(&mut self) {
        let mut gb = vec![0u8; 2048];
        let mut jb = vec![0u8; 2048];
        let g = self
            .gset
            .get_mut::<udp::Socket<'_>>(self.gudp)
            .recv_slice(&mut gb)
            .ok()
            .map(|(n, _)| n);
        let j = match &mut self.ja.j().upper.second.rows.0[0].socket {
            Some(Socket::Udp(s)) => s.recv_slice(&mut jb).ok().map(|(n, _)| n),
            _ => panic!("the join's UDP socket"),
        };
        self.same("udp recv_slice", &g, &j);
    }

    fn b_actions(&mut self) {
        if self.rng.chance(30) {
            for h in self.btcp.clone() {
                let s = self.bset.get_mut::<tcp::Socket<'_>>(h);
                if s.can_send() {
                    let n = 1 + self.rng.below(2000) as usize;
                    let _ = s.send_slice(&vec![0x55; n]);
                }
            }
        }
        for h in self.btcp.clone() {
            let s = self.bset.get_mut::<tcp::Socket<'_>>(h);
            let mut sink = [0u8; 4096];
            while let Ok(n) = s.recv_slice(&mut sink) {
                if n == 0 {
                    break;
                }
            }
        }
        if self.rng.chance(15) {
            let to: IpEndpoint = if self.shape.ipv6 && self.rng.chance(40) {
                (IpAddress::Ipv6(v6(1)), UDP_PORT).into()
            } else {
                (IpAddress::Ipv4(v4(1)), UDP_PORT).into()
            };
            let n = 1 + self.rng.below(1200) as usize;
            let _ = self
                .bset
                .get_mut::<udp::Socket<'_>>(self.budp)
                .send_slice(&vec![0x44; n], to);
        }
        let mut sink = [0u8; 2048];
        while self
            .bset
            .get_mut::<udp::Socket<'_>>(self.budp)
            .recv_slice(&mut sink)
            .is_ok()
        {}
    }

    fn step(&mut self) {
        for _ in 0..=self.rng.below(3) {
            let i = self.rng.below(TCP_SOCKETS as u64) as usize;
            match self.rng.below(12) {
                0 | 1 => self.connect(i),
                2..=4 => self.send(i),
                5 | 6 => self.recv(i),
                7 => {
                    let abort = self.rng.chance(30);
                    self.close(i, abort);
                }
                8 | 9 => self.udp_send(),
                _ => self.udp_recv(),
            }
        }
        self.b_actions();
        self.now += match self.rng.below(10) {
            0 => 0,
            1..=5 => 1 + self.rng.below(20),
            6 | 7 => 100 + self.rng.below(900),
            8 => 1000 + self.rng.below(5000),
            _ => 10_000 + self.rng.below(60_000),
        };
        self.settle(20);
    }

    fn run(&mut self, steps: usize) {
        self.settle(30);
        for _ in 0..steps {
            self.step();
        }
    }
}

fn run_shape(shape: Shape, first: u64, seeds: u64, steps: usize) -> (u64, Counts) {
    let mut total = Counts::default();
    let mut differ = 0;
    let mut kinds: BTreeMap<String, (u64, String)> = BTreeMap::new();
    for seed in first..first + seeds {
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut join_rows = [SocketStorage::EMPTY];
            let mut w = World::new(shape, seed, &mut join_rows);
            w.run(steps);
            w.counts
        }));
        match r {
            Ok(c) => {
                total.polls += c.polls;
                total.frames += c.frames;
                total.starved_polls += c.starved_polls;
                total.mixed_polls += c.mixed_polls;
                for (k, v) in c.seen {
                    *total.seen.entry(k).or_default() += v;
                }
            }
            Err(e) => {
                differ += 1;
                let msg = e
                    .downcast_ref::<String>()
                    .cloned()
                    .or_else(|| e.downcast_ref::<&str>().map(|s| String::from(*s)))
                    .unwrap_or_default();
                let key = msg
                    .lines()
                    .next()
                    .unwrap_or("")
                    .split(": Shape")
                    .next()
                    .unwrap_or("")
                    .split(" at ")
                    .next()
                    .unwrap_or("")
                    .into();
                kinds.entry(key).or_insert((0, msg)).0 += 1;
            }
        }
    }
    std::println!(
        "== {shape:?}: seeds {first}..{} x {steps} steps: {differ} differ; ran {total:?}",
        first + seeds
    );
    for (k, (n, example)) in &kinds {
        std::println!("-- {n} seeds first differ at: {k}\n   example: {example}\n");
    }
    (differ, total)
}

const SHAPES: [(Shape, u64, usize); 6] = [
    (
        Shape {
            medium: Medium::Ip,
            ipv6: true,
            drop: 5,
            starve: 0,
        },
        24,
        200,
    ),
    (
        Shape {
            medium: Medium::Ip,
            ipv6: true,
            drop: 5,
            starve: 20,
        },
        24,
        200,
    ),
    (
        Shape {
            medium: Medium::Ethernet,
            ipv6: true,
            drop: 5,
            starve: 0,
        },
        24,
        200,
    ),
    (
        Shape {
            medium: Medium::Ethernet,
            ipv6: true,
            drop: 5,
            starve: 20,
        },
        24,
        200,
    ),
    (
        Shape {
            medium: Medium::Ethernet,
            ipv6: false,
            drop: 0,
            starve: 30,
        },
        12,
        200,
    ),
    (
        Shape {
            medium: Medium::Ip,
            ipv6: false,
            drop: 0,
            starve: 30,
        },
        12,
        200,
    ),
];

/// `Interface::poll` against the join on every shape; the test fails when
/// any seed differs.
#[test]
fn one_world_traced() {
    if std::env::var("TRACE").is_err() {
        return;
    }
    let mut join_rows = [SocketStorage::EMPTY];
    let mut w = World::new(SHAPES[0].0, 0, &mut join_rows);
    w.run(20);
}

#[test]
fn interface_poll_against_the_join() {
    let mut differ = 0;
    let mut worlds = 0;
    for (shape, seeds, steps) in SHAPES {
        differ += run_shape(shape, 0, seeds, steps).0;
        worlds += seeds;
    }
    std::println!("== {worlds} worlds, {differ} differ");
    assert_eq!(differ, 0, "seeds where Interface::poll and the join differ");
}

/// The same shapes on seeds the run above does not use: ten times as many,
/// each run twice as long.
#[test]
fn interface_poll_against_the_join_more_seeds() {
    let mut differ = 0;
    let mut worlds = 0;
    for (shape, seeds, steps) in SHAPES {
        differ += run_shape(shape, 1000, 10 * seeds, 2 * steps).0;
        worlds += 10 * seeds;
    }
    std::println!("== {worlds} worlds, {differ} differ");
    assert_eq!(differ, 0, "seeds where Interface::poll and the join differ");
}
