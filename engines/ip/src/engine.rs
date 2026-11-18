//! The engine state (`IpSpec.Machine`), its construction (`IpSpec.Initial`)
//! and the steps that do not read packets: settings, queries, route and
//! Path MTU advice, the clock, and the queue drains.

use fictionet_core::Queue;

use crate::config::{self, Config, LOOPBACK6};
use crate::reassembly::Buffer;
use crate::types::{Address, Fifo, Held, LinkCast, Rows};
use crate::wire::{be32, be128, byte_at};

/// A datagram for an upper layer (`StackBoundary.IpDelivery`). `header` is
/// the received IPv4 header with its options, or every IPv6 header before
/// the upper-layer header; `invoking` is the packet an error about it quotes.
pub struct Delivery<B> {
    pub source: Address,
    pub destination: Address,
    pub protocol: u8,
    pub spec_dest: Option<Address>,
    pub reportable: bool,
    pub header: Held<B>,
    pub payload: Held<B>,
    pub invoking: Held<B>,
}

/// An ICMP or ICMPv6 message with the IP fields its checks need
/// (`StackBoundary.Control`).
pub struct Control<B> {
    pub source: Address,
    pub destination: Address,
    pub hop_limit: u8,
    pub fragment_header: bool,
    pub spec_dest: Option<Address>,
    pub header: Held<B>,
    pub bytes: Held<B>,
}

// Written out: the derived `Clone` clones the `Option` field with the
// standard library's `Option::clone`, which Aeneas translates to an axiom.
impl<B: Clone> Clone for Delivery<B> {
    fn clone(&self) -> Self {
        Self {
            source: self.source,
            destination: self.destination,
            protocol: self.protocol,
            spec_dest: self.spec_dest,
            reportable: self.reportable,
            header: self.header.clone(),
            payload: self.payload.clone(),
            invoking: self.invoking.clone(),
        }
    }
}

impl<B: Clone> Clone for Control<B> {
    fn clone(&self) -> Self {
        Self {
            source: self.source,
            destination: self.destination,
            hop_limit: self.hop_limit,
            fragment_header: self.fragment_header,
            spec_dest: self.spec_dest,
            header: self.header.clone(),
            bytes: self.bytes.clone(),
        }
    }
}

/// An ICMP error due to the source of `invoking` (`IpSpec.Report`).
#[derive(Clone)]
pub struct Report<B> {
    pub ipv6: bool,
    pub kind: u8,
    pub code: u8,
    pub pointer: u32,
    pub invoking: Held<B>,
}

/// A received ICMP error for the transport named by its quote
/// (`StackBoundary.TransportError`). The message is the control's octets.
pub struct TransportError<B> {
    pub control: Control<B>,
    pub protocol: u8,
    pub original_header: Held<B>,
    pub quoted: Held<B>,
}

/// A Path MTU notice: the path and its estimate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PathNotice {
    pub source: Address,
    pub destination: Address,
    pub tos: u8,
    pub mtu: u32,
}

/// A send (`StackBoundary.IpSend`), without IP options.
pub struct Send<B> {
    pub source: Address,
    pub destination: Address,
    pub protocol: u8,
    pub tos: u8,
    pub hop_limit: Option<u8>,
    pub dont_fragment: bool,
    pub payload: Held<B>,
    pub receiver_limit: Option<u32>,
    pub initializing: bool,
}

/// What the engine hands up (`IpSpec.Output`).
pub enum Output<B> {
    Ipsec(Delivery<B>),
    /// `handle` names the delivery when the transport releases it.
    Deliver(Delivery<B>, u64),
    Icmp(Control<B>),
    IcmpUser(Control<B>),
    Neighbor(Control<B>),
    TransportError(TransportError<B>),
    PathMtuChanged(PathNotice),
    PathMtuProbeDue(PathNotice),
    RouteChanged {
        destination: Address,
        tos: u8,
        gateway: Address,
    },
    Refused(Send<B>),
    RefusedSetting(u32),
    Sizes {
        receive: u64,
        send: u64,
    },
    Source(Option<Address>),
}

/// The semantic ICMP message an outgoing report or reply carries: type,
/// code, the four octets after the checksum, and the data.
#[derive(Clone)]
pub struct IcmpOut<B> {
    pub kind: u8,
    pub code: u8,
    pub rest: u32,
    pub data: Held<B>,
}

/// An ICMP message waiting for the encoder (`IpSpec.IcmpOutgoing`), without
/// IP options.
#[derive(Clone)]
pub struct IcmpOutgoing<B> {
    pub source: Address,
    pub destination: Address,
    pub tos: u8,
    pub hop_limit: u8,
    pub message: IcmpOut<B>,
    pub fragment: bool,
}

/// A packet for the link and its next hop (`StackBoundary.Frame`): the
/// headers the engine wrote, then a range of the sender's buffer.
#[derive(Clone)]
pub struct Frame<B> {
    pub next_hop: Address,
    pub head: [u8; 72],
    pub head_len: u8,
    pub body: Held<B>,
}

/// A transmission failure the link reports (`StackBoundary.LinkFailure`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinkFailure {
    pub source: Address,
    pub destination: Address,
    pub tos: u8,
    pub next_hop: Address,
}

/// Reassembly and identification keys (`IpSpec.Key`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Key {
    V4 {
        source: u32,
        destination: u32,
        protocol: u8,
        id: u16,
    },
    V6 {
        source: u128,
        destination: u128,
        id: u32,
    },
}

impl Key {
    pub(crate) fn same(&self, other: &Key) -> bool {
        match (self, other) {
            (
                Key::V4 {
                    source: a,
                    destination: b,
                    protocol: c,
                    id: d,
                },
                Key::V4 {
                    source: e,
                    destination: f,
                    protocol: g,
                    id: h,
                },
            ) => (*a == *e) & (*b == *f) & (*c == *g) & (*d == *h),
            (
                Key::V6 {
                    source: a,
                    destination: b,
                    id: c,
                },
                Key::V6 {
                    source: d,
                    destination: e,
                    id: f,
                },
            ) => (*a == *d) & (*b == *e) & (*c == *f),
            (Key::V4 { .. }, Key::V6 { .. }) => false,
            (Key::V6 { .. }, Key::V4 { .. }) => false,
        }
    }

    pub(crate) fn storage(&self) -> u64 {
        match self {
            Key::V4 { .. } => 8,
            Key::V6 { .. } => 32,
        }
    }
}

/// A path's MTU estimate (`IpSpec.PathMtu`).
#[derive(Clone, Copy, Debug)]
pub struct PathMtu {
    pub source: Address,
    pub destination: Address,
    pub tos: u8,
    pub mtu: u32,
    pub last_error: Option<u64>,
    pub last_increase: Option<u64>,
    pub last_probe: Option<u64>,
    pub probe_mtu: Option<u32>,
}

/// A route cache entry (`IpSpec.Route`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Route {
    pub destination: Address,
    pub tos: u8,
    pub gateway: Address,
}

/// One received fragment, kept as a range of its packet.
pub struct Fragment<B> {
    pub start: u32,
    pub more: bool,
    pub ecn: u8,
    pub data: Held<B>,
}

/// What the offset-zero fragment brings (`IpSpec.Zero`). For IPv6 the
/// header's octet at `next_header_field` reads as `next_header`.
pub struct Zero<B> {
    pub header: Held<B>,
    pub next_header_field: u16,
    pub next_header: u8,
    pub invoking: Held<B>,
    pub reportable: bool,
    pub link_group: bool,
}

/// One datagram in reassembly (`IpSpec.Reassembly`).
pub struct Reassembly<B, const F: usize> {
    pub key: Key,
    pub first: u64,
    pub fragments: Rows<Fragment<B>, F>,
    pub last: Option<u32>,
    pub zero: Option<Zero<B>>,
    pub abandoned: bool,
}

/// A packet sent, kept for checking later Path MTU reports (`IpSpec.SentPacket`).
pub struct Sent<B> {
    pub ipv6: bool,
    pub frame: Frame<B>,
    pub expires: u64,
}

/// An identification in use (`IpSpec.Machine.recent`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Recent {
    pub key: Key,
    pub expires: u64,
}

/// A delivery kept until the transport releases it or reports an absent port.
pub struct Delivered<B> {
    pub delivery: Delivery<B>,
    pub handle: u64,
}

/// What the engine takes (`IpSpec.Message`), less the queue drains, which are
/// `Ip::take_received` and `Ip::take_transmitted`, and the encoder step,
/// which is `Ip::emit_icmp`.
pub enum Message<B> {
    Packet4(B, LinkCast),
    /// The flag is link multicast or broadcast.
    Packet6(B, bool),
    LinkFailure(LinkFailure),
    Tick(u64),
    Send(Send<B>),
    PortUnreachable4(Held<B>, LinkCast),
    PortUnreachable6(Held<B>, bool),
    /// The transport consumed the delivery with this handle.
    ReleaseDelivery(u64),
    SetTtl(u32),
    SetHopLimit(u32),
    MaxSizes4 {
        source: u32,
        destination: u32,
        tos: u8,
    },
    MaxSizes6 {
        source: u128,
        destination: u128,
        tos: u8,
    },
    ProbeSucceeded {
        source: Address,
        destination: Address,
        tos: u8,
        mtu: u32,
    },
    SourceFor4 {
        remote: u32,
        tos: u8,
    },
    SourceFor6 {
        remote: u128,
        tos: u8,
    },
    Advise {
        positive: bool,
        local: Address,
        remote: Address,
        tos: u8,
    },
}

/// The engine.
pub struct Ip<B, const Q: usize, const S: usize, const F: usize, const H: usize> {
    pub(crate) now: u64,
    pub(crate) storage: u64,
    pub(crate) ttl: u8,
    pub(crate) hop_limit: u8,
    pub(crate) next_id4: u16,
    pub(crate) next_handle: u64,
    pub(crate) error_credit: u64,
    pub(crate) error_send_credit: u64,
    pub(crate) received: Queue<Output<B>, Q>,
    pub(crate) transmitted: Queue<Frame<B>, Q>,
    pub(crate) icmp: Fifo<IcmpOutgoing<B>, Q>,
    pub(crate) delivered: Rows<Delivered<B>, Q>,
    pub(crate) slots: Rows<Reassembly<B, F>, S>,
    pub(crate) recent: Fifo<Recent, H>,
    pub(crate) sent: Fifo<Sent<B>, H>,
    pub(crate) paths: Rows<PathMtu, H>,
    pub(crate) routes: Rows<Route, H>,
    pub(crate) failed: Rows<Address, H>,
    pub(crate) config: Config,
    /// Where a reassembled datagram is put together before it is copied
    /// into a buffer of its own: the largest IPv4 datagram.
    pub(crate) scratch: alloc::vec::Vec<u8>,
}

/// Times stay below this, so adding a lifetime never overflows.
pub(crate) const TIME_LIMIT: u64 = 4_611_686_018_427_387_904;

// ---------------------------------------------------------------------------
// Storage (`IpSpec.Machine.storage`): every retained list cell is one, plus
// its variable octets.

pub(crate) fn spec_storage(a: &Option<Address>) -> u64 {
    match a {
        Some(a) => a.octets(),
        None => 0,
    }
}

pub(crate) fn delivery_storage<B: AsRef<[u8]>>(d: &Delivery<B>) -> u64 {
    d.source.octets()
        + d.destination.octets()
        + d.header.len()
        + spec_storage(&d.spec_dest)
        + d.payload.len()
        + d.invoking.len()
}

pub(crate) fn control_storage<B: AsRef<[u8]>>(c: &Control<B>) -> u64 {
    c.source.octets()
        + c.destination.octets()
        + c.header.len()
        + spec_storage(&c.spec_dest)
        + c.bytes.len()
}

/// The data octets of a received ICMP message's semantic value.
pub(crate) fn control_message_storage<B: AsRef<[u8]>>(ipv6: bool, c: &Control<B>) -> u64 {
    let bytes = c.bytes.bytes();
    let kind = byte_at(bytes, 0);
    let length = c.bytes.len();
    let known4 = (kind == 0)
        | (kind == 3)
        | (kind == 4)
        | (kind == 5)
        | (kind == 8)
        | (kind == 11)
        | (kind == 12);
    let known6 =
        (kind == 1) | (kind == 2) | (kind == 3) | (kind == 4) | (kind == 128) | (kind == 129);
    let eight = if length > 8 { length - 8 } else { 0 };
    let four = if length > 4 { length - 4 } else { 0 };
    if ipv6 {
        if known6 { eight } else { four }
    } else if known4 {
        eight
    } else if (kind == 13) | (kind == 14) | (kind == 15) | (kind == 16) {
        0
    } else {
        four
    }
}

pub(crate) fn output_storage<B: AsRef<[u8]>>(o: &Output<B>) -> u64 {
    match o {
        Output::Ipsec(d) => delivery_storage(d),
        Output::Deliver(d, _) => delivery_storage(d),
        Output::Icmp(c) => control_storage(c),
        Output::Neighbor(c) => control_storage(c),
        Output::IcmpUser(c) => control_storage(c) + control_message_storage(c.source.is_v6(), c),
        Output::TransportError(e) => {
            control_storage(&e.control)
                + e.original_header.len()
                + e.quoted.len()
                + control_message_storage(e.control.source.is_v6(), &e.control)
        }
        Output::PathMtuChanged(n) => n.source.octets() + n.destination.octets(),
        Output::PathMtuProbeDue(n) => n.source.octets() + n.destination.octets(),
        Output::RouteChanged {
            destination,
            gateway,
            ..
        } => destination.octets() + gateway.octets(),
        Output::Refused(r) => r.source.octets() + r.destination.octets() + r.payload.len(),
        Output::RefusedSetting(_) => 0,
        Output::Sizes { .. } => 0,
        Output::Source(a) => spec_storage(a),
    }
}

pub(crate) fn frame_storage<B: AsRef<[u8]>>(f: &Frame<B>) -> u64 {
    f.next_hop.octets() + f.head_len as u64 + f.body.len()
}

pub(crate) fn outgoing_storage<B: AsRef<[u8]>>(o: &IcmpOutgoing<B>) -> u64 {
    // Every message the engine originates carries its data after eight octets.
    o.source.octets() + o.destination.octets() + o.message.data.len()
}

pub(crate) fn reassembly_storage<B: AsRef<[u8]>, const F: usize>(r: &Reassembly<B, F>) -> u64 {
    let mut total = 0u64;
    let mut i = 0;
    while i < r.fragments.len() {
        if let Some(f) = r.fragments.get(i) {
            total += 1 + f.data.len();
        }
        i += 1;
    }
    match &r.zero {
        Some(z) => total + z.header.len() + z.invoking.len(),
        None => total,
    }
}

// ---------------------------------------------------------------------------
// Addresses (`IpSpec` section "IPv4 addresses" and the IPv6 tests).

pub(crate) fn multicast4(a: u32) -> bool {
    a >> 28 == 14
}

pub(crate) fn class_e4(a: u32) -> bool {
    a >> 28 == 15
}

pub(crate) fn loopback4(a: u32) -> bool {
    a >> 24 == 127
}

pub(crate) fn multicast6(a: u128) -> bool {
    a >> 120 == 0xff
}

impl Config {
    pub(crate) fn local4(&self, a: u32) -> bool {
        let n = self.local4.count();
        let mut i = 0;
        while i < n {
            if self.local4.items[i].address == a {
                return true;
            }
            i += 1;
        }
        false
    }

    /// The mask of the host address `a`, or zero for an address the host
    /// does not have.
    pub(crate) fn mask4(&self, a: u32) -> u32 {
        let n = self.local4.count();
        let mut i = 0;
        while i < n {
            let local = self.local4.items[i];
            if local.address == a {
                return local.mask;
            }
            i += 1;
        }
        0
    }

    /// The first host address: the specific destination of a group
    /// datagram and the source this host gives.
    pub(crate) fn first_local4(&self) -> Option<u32> {
        if self.local4.count() == 0 {
            return None;
        }
        Some(self.local4.items[0].address)
    }

    pub(crate) fn broadcast_to4(&self, a: u32) -> bool {
        if a == u32::MAX {
            return true;
        }
        if a == 0 {
            return true;
        }
        self.broadcast4.has(a)
    }

    pub(crate) fn destined4(&self, a: u32) -> bool {
        if loopback4(a) {
            return false;
        }
        if self.local4(a) {
            return true;
        }
        if self.broadcast_to4(a) {
            return true;
        }
        multicast4(a) & self.groups4.has(a)
    }

    pub(crate) fn valid_source4(&self, a: u32) -> bool {
        if a == u32::MAX {
            return false;
        }
        if self.broadcast4.has(a) {
            return false;
        }
        !(multicast4(a) | loopback4(a) | class_e4(a))
    }

    pub(crate) fn single_host4(&self, a: u32) -> bool {
        if a >> 24 == 0 {
            return false;
        }
        self.valid_source4(a)
    }

    pub(crate) fn same_net4(&self, a: u32, b: u32) -> bool {
        let mask = self.mask4(a);
        (b & mask) == (a & mask)
    }

    pub(crate) fn connected4(&self, source: u32, destination: u32) -> bool {
        if self.local4(source) {
            if self.same_net4(source, destination) {
                return true;
            }
        }
        self.broadcast_to4(destination)
    }

    /// Whether `g` is on the network of one of the host's addresses
    /// (`IpSpec.sameNet4`).
    pub(crate) fn on_local_net4(&self, g: u32) -> bool {
        let n = self.local4.count();
        let mut i = 0;
        while i < n {
            if self.same_net4(self.local4.items[i].address, g) {
                return true;
            }
            i += 1;
        }
        false
    }

    pub(crate) fn own6(&self, a: u128) -> bool {
        self.own6.has(a)
    }

    pub(crate) fn anycast6(&self, a: u128) -> bool {
        self.anycast6.has(a)
    }

    /// Whether an own address has the low 24 bits of `a`: `a` is then its
    /// solicited-node group when it has that group's prefix.
    fn solicited(&self, a: u128) -> bool {
        let n = self.own6.count();
        let mut i = 0;
        while i < n {
            if self.own6.items[i] & 0xff_ffff == a & 0xff_ffff {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Joined groups: all-nodes (ff01::1, ff02::1), the solicited-node group
    /// of each own address (ff02::1:ffXX:XXXX), and the listed groups.
    pub(crate) fn groups6(&self, a: u128) -> bool {
        if a == 0xff01_0000_0000_0000_0000_0000_0000_0001 {
            return true;
        }
        if a == 0xff02_0000_0000_0000_0000_0000_0000_0001 {
            return true;
        }
        if a >> 24 == 0x00ff_0200_0000_0000_0000_0000_01ff {
            if self.solicited(a) {
                return true;
            }
        }
        self.groups6.has(a)
    }

    pub(crate) fn on_link6(&self, a: u128) -> bool {
        let n = self.on_link6.count();
        let mut i = 0;
        while i < n {
            let p = self.on_link6.items[i];
            if p.bits == 0 {
                return true;
            }
            if p.bits <= 128 {
                let shift = 128 - p.bits as u32;
                if (a >> shift) == (p.prefix >> shift) {
                    return true;
                }
            }
            i += 1;
        }
        false
    }

    pub(crate) fn on_link_to6(&self, a: u128) -> bool {
        if self.on_link6(a) {
            return true;
        }
        // fe80::/10.
        if a >> 118 == 0x3fa {
            return true;
        }
        multicast6(a) & ((a >> 112) & 0xf <= 2)
    }

    /// EMTU_R bounded by the 16-bit Total Length (`IpSpec.limit4`).
    pub(crate) fn limit4(&self) -> u64 {
        if self.emtu4 < 65535 {
            self.emtu4 as u64
        } else {
            65535
        }
    }

    pub(crate) fn gateway_count(&self, ipv6: bool) -> usize {
        if ipv6 {
            self.gateways6.count()
        } else {
            self.gateways4.count()
        }
    }

    /// The default gateway at `at` of a family; `at` is below its count.
    pub(crate) fn gateway(&self, ipv6: bool, at: usize) -> Address {
        if ipv6 {
            Address::V6(self.gateways6.items[at])
        } else {
            Address::V4(self.gateways4.items[at])
        }
    }
}

/// `IpSpec.maxMessage6`.
pub(crate) fn max_message6(budget: u64) -> u64 {
    let body = if budget > 40 { budget - 40 } else { 0 };
    let ordinary = if body < 65535 { body } else { 65535 };
    let capped = if body < 0xffff_ffff {
        body
    } else {
        0xffff_ffff
    };
    let jumbo = if capped > 8 { capped - 8 } else { 0 };
    if ordinary < jumbo { jumbo } else { ordinary }
}

/// The TOS a route or path is kept under (`IpSpec.routeTos`).
pub(crate) fn route_tos(ipv6: bool, tos: u8) -> u8 {
    if ipv6 { 0 } else { tos }
}

pub(crate) fn path_on(e: &PathMtu, source: &Address, destination: &Address, tos: u8) -> bool {
    if e.source.is_v6() != destination.is_v6() {
        return false;
    }
    e.source.same(source)
        & e.destination.same(destination)
        & (e.tos == route_tos(destination.is_v6(), tos))
}

pub(crate) fn route_on(r: &Route, destination: &Address, tos: u8) -> bool {
    r.destination.same(destination) & (r.tos == route_tos(destination.is_v6(), tos))
}

impl<B: Buffer, const Q: usize, const S: usize, const F: usize, const H: usize> Ip<B, Q, S, F, H> {
    /// An engine for `host` at time `now`, or none when the configuration
    /// breaks a limit of the RFCs (`IpSpec.Config.Valid`).
    pub fn new(host: Config, now: u64) -> Option<Self> {
        if !config::valid(&host, S) {
            return None;
        }
        if now >= TIME_LIMIT {
            return None;
        }
        let credit = host.error_burst as u64 * 1000;
        Some(Self {
            now,
            storage: 0,
            ttl: host.default_ttl,
            hop_limit: host.default_hop_limit,
            next_id4: 0,
            next_handle: 0,
            error_credit: credit,
            error_send_credit: credit,
            received: Queue::new(),
            transmitted: Queue::new(),
            icmp: Fifo::new(),
            delivered: Rows::new(),
            slots: Rows::new(),
            recent: Fifo::new(),
            sent: Fifo::new(),
            paths: Rows::new(),
            routes: Rows::new(),
            failed: Rows::new(),
            config: host,
            scratch: alloc::vec![0u8; 65535],
        })
    }

    /// The engine's clock.
    pub fn now(&self) -> u64 {
        self.now
    }

    /// Retained records and octets, as the spec counts them.
    pub fn storage(&self) -> u64 {
        self.storage
    }

    /// Whether the upper queue holds an item.
    pub fn holds_received(&self) -> bool {
        !self.received.is_empty()
    }

    /// Whether the link queue holds a frame.
    pub fn holds_transmitted(&self) -> bool {
        !self.transmitted.is_empty()
    }

    /// Whether an ICMP message waits for the encoder.
    pub fn holds_icmp(&self) -> bool {
        !self.icmp.is_empty()
    }

    /// Whether `delta` more octets and records fit the storage budget.
    pub(crate) fn fits(&self, delta: u64) -> bool {
        if self.storage > self.config.state_budget {
            return false;
        }
        delta <= self.config.state_budget - self.storage
    }

    /// Hands up the oldest output (`takeReceived`).
    pub fn take_received(&mut self) -> Option<Output<B>> {
        match self.received.pop() {
            Some(o) => {
                let charge = 1 + output_storage(&o);
                self.release_storage(charge);
                Some(o)
            }
            None => None,
        }
    }

    /// Hands the oldest frame to the link (`takeTransmitted`).
    pub fn take_transmitted(&mut self) -> Option<Frame<B>> {
        match self.transmitted.pop() {
            Some(f) => {
                let charge = 1 + frame_storage(&f);
                self.release_storage(charge);
                Some(f)
            }
            None => None,
        }
    }

    /// Queues one output for the upper layer, when it fits. Changes nothing
    /// otherwise.
    pub(crate) fn emit(&mut self, o: Output<B>) -> bool {
        let charge = 1 + output_storage(&o);
        if !self.fits(charge) {
            return false;
        }
        match self.received.push(o) {
            Ok(()) => {
                self.storage += charge;
                true
            }
            Err(_) => false,
        }
    }

    /// Takes one message. Returns whether it was taken: when it was not, the
    /// engine is as it was (busy, or an input the engine does not take).
    pub fn step(&mut self, message: Message<B>) -> bool {
        match message {
            Message::Packet4(bytes, link) => self.packet4(bytes, link),
            Message::Packet6(bytes, group) => self.packet6(bytes, group),
            Message::LinkFailure(failure) => self.link_failure(failure),
            Message::Tick(now) => self.tick(now),
            Message::Send(request) => self.send(request),
            Message::PortUnreachable4(packet, link) => self.port_unreachable4(packet, link),
            Message::PortUnreachable6(packet, group) => self.port_unreachable6(packet, group),
            Message::ReleaseDelivery(handle) => self.release(handle),
            Message::SetTtl(value) => self.set_ttl(value),
            Message::SetHopLimit(value) => self.set_hop_limit(value),
            Message::MaxSizes4 {
                source,
                destination,
                tos,
            } => self.max_sizes4(source, destination, tos),
            Message::MaxSizes6 {
                source,
                destination,
                tos,
            } => self.max_sizes6(source, destination, tos),
            Message::ProbeSucceeded {
                source,
                destination,
                tos,
                mtu,
            } => self.probe_succeeded(source, destination, tos, mtu),
            Message::SourceFor4 { remote, tos } => self.source_for4(remote, tos),
            Message::SourceFor6 { remote, tos } => self.source_for6(remote, tos),
            Message::Advise {
                positive,
                local,
                remote,
                tos,
            } => self.advise(positive, local, remote, tos),
        }
    }

    /// RFC 1122 3.2.1.7: the TTL is configurable and never zero.
    pub(crate) fn set_ttl(&mut self, value: u32) -> bool {
        if value > 0 {
            if value <= 255 {
                self.ttl = value as u8;
                return true;
            }
        }
        self.emit(Output::RefusedSetting(value))
    }

    pub(crate) fn set_hop_limit(&mut self, value: u32) -> bool {
        if value <= 255 {
            self.hop_limit = value as u8;
            return true;
        }
        self.emit(Output::RefusedSetting(value))
    }

    /// The Path MTU estimate held for a path (`IpSpec.Machine.knownMtu`).
    pub(crate) fn known_mtu(
        &self,
        source: &Address,
        destination: &Address,
        tos: u8,
    ) -> Option<u32> {
        let mut i = 0;
        while i < self.paths.len() {
            if let Some(e) = self.paths.get(i) {
                if path_on(e, source, destination, tos) {
                    return Some(e.mtu);
                }
            }
            i += 1;
        }
        None
    }

    /// EMTU_S for IPv4 (`IpSpec.emtuS4`).
    pub(crate) fn emtu_s4(&self, source: u32, destination: u32, tos: u8) -> u64 {
        match self.known_mtu(&Address::V4(source), &Address::V4(destination), tos) {
            Some(v) => v as u64,
            None => {
                let first = self.config.discover4 | self.config.connected4(source, destination);
                if first | (self.config.mtu4 < 576) {
                    self.config.mtu4 as u64
                } else {
                    576
                }
            }
        }
    }

    /// EMTU_S for IPv6 (`IpSpec.emtuS6`).
    pub(crate) fn emtu_s6(&self, source: u128, destination: u128) -> u64 {
        match self.known_mtu(&Address::V6(source), &Address::V6(destination), 0) {
            Some(v) => v as u64,
            None => {
                if self.config.discover6 | self.config.on_link_to6(destination) {
                    self.config.mtu6 as u64
                } else {
                    1280
                }
            }
        }
    }

    /// RFC 1122 3.3.3 and 3.4 GET_MAXSIZES for IPv4.
    pub(crate) fn max_sizes4(&mut self, source: u32, destination: u32, tos: u8) -> bool {
        let limit = self.config.limit4();
        let emtu = self.emtu_s4(source, destination, tos);
        let send = if emtu < 65535 { emtu } else { 65535 };
        let receive = if limit > 20 { limit - 20 } else { 0 };
        let send = if send > 20 { send - 20 } else { 0 };
        self.emit(Output::Sizes { receive, send })
    }

    /// GET_MAXSIZES for IPv6.
    pub(crate) fn max_sizes6(&mut self, source: u128, destination: u128, tos: u8) -> bool {
        let _ = tos;
        let receive = max_message6(self.config.emtu6 as u64);
        let send = max_message6(self.emtu_s6(source, destination));
        self.emit(Output::Sizes { receive, send })
    }

    /// RFC 1122 3.3.4.2 and 3.4 GET_SRCADDR for IPv4: the first host address.
    pub(crate) fn source_for4(&mut self, remote: u32, tos: u8) -> bool {
        let _ = (remote, tos);
        let choice = match self.config.first_local4() {
            Some(a) => Some(Address::V4(a)),
            None => None,
        };
        self.emit(Output::Source(choice))
    }

    /// GET_SRCADDR for IPv6: the first own address that is not loopback.
    pub(crate) fn source_for6(&mut self, remote: u128, tos: u8) -> bool {
        let _ = (remote, tos);
        let choice = match first_assignable6(&self.config) {
            Some(a) => Some(Address::V6(a)),
            None => None,
        };
        self.emit(Output::Source(choice))
    }

    /// Lowers the storage count by `charge`.
    pub(crate) fn release_storage(&mut self, charge: u64) {
        self.storage = if self.storage >= charge {
            self.storage - charge
        } else {
            0
        };
    }

    /// The transport consumed a delivery (`releaseDelivery`). The first held
    /// delivery equal to it goes.
    pub(crate) fn release(&mut self, handle: u64) -> bool {
        let at = match self.delivered_at(handle) {
            Some(at) => at,
            None => return false,
        };
        let first = self.first_equal(at);
        self.forget(first);
        true
    }

    pub(crate) fn delivered_at(&self, handle: u64) -> Option<usize> {
        let mut i = 0;
        while i < self.delivered.len() {
            let hit = match self.delivered.get(i) {
                Some(d) => d.handle == handle,
                None => false,
            };
            if hit {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    /// Whether the held deliveries at `i` and `at` are equal.
    fn equal_at(&self, i: usize, at: usize) -> bool {
        match (self.delivered.get(i), self.delivered.get(at)) {
            (Some(d), Some(target)) => same_delivered(d, target),
            _ => false,
        }
    }

    /// The first held delivery equal to the one at `at`.
    fn first_equal(&self, at: usize) -> usize {
        let mut i = 0;
        while i < at {
            if self.equal_at(i, at) {
                return i;
            }
            i += 1;
        }
        at
    }

    /// The storage of the held delivery at `at`.
    pub(crate) fn delivered_charge(&self, at: usize) -> u64 {
        match self.delivered.get(at) {
            Some(d) => delivered_storage(d),
            None => 0,
        }
    }

    /// The route at `i`, if there is one.
    pub(crate) fn route_at(&self, i: usize) -> (bool, Route) {
        match self.routes.get(i) {
            Some(r) => (true, copy_route(r)),
            None => (false, NO_ROUTE),
        }
    }

    /// The path entry at `i`, if there is one.
    pub(crate) fn path_at(&self, i: usize) -> (bool, PathMtu) {
        match self.paths.get(i) {
            Some(e) => (true, copy_path(e)),
            None => (false, NO_PATH),
        }
    }

    /// The storage of the reassembly at `at`.
    pub(crate) fn slot_charge(&self, at: usize) -> u64 {
        match self.slots.get(at) {
            Some(r) => slot_storage(r),
            None => 0,
        }
    }

    pub(crate) fn forget(&mut self, at: usize) {
        let charge = self.delivered_charge(at);
        let _ = self.delivered.remove(at);
        self.release_storage(charge);
    }

    /// The gateway the route cache holds for a destination (`IpSpec.Machine.route`).
    pub(crate) fn route(&self, destination: &Address, tos: u8) -> Option<Address> {
        let mut i = 0;
        while i < self.routes.len() {
            let (present, r) = self.route_at(i);
            if present & route_on(&r, destination, tos) {
                return Some(r.gateway);
            }
            i += 1;
        }
        None
    }

    /// Whether the failed mark at `i` is on `g`.
    fn failed_at_is(&self, i: usize, g: &Address) -> bool {
        match self.failed.get(i) {
            Some(f) => f.same(g),
            None => false,
        }
    }

    pub(crate) fn failed_gateway(&self, g: &Address) -> bool {
        let mut i = 0;
        while i < self.failed.len() {
            let hit = match self.failed.get(i) {
                Some(f) => f.same(g),
                None => false,
            };
            if hit {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Removes every failed mark on `g`.
    pub(crate) fn unfail(&mut self, g: &Address) {
        let mut i = 0;
        while i < self.failed.len() {
            if self.failed_at_is(i, g) {
                let _ = self.failed.remove(i);
                self.release_storage(1 + g.octets());
            } else {
                i += 1;
            }
        }
    }

    /// The first default gateway of the family other than `g`; with
    /// `working`, only one not judged failed.
    fn other_gateway(&self, ipv6: bool, g: &Address, working: bool) -> Option<Address> {
        let n = self.config.gateway_count(ipv6);
        let mut i = 0;
        while i < n {
            let c = self.config.gateway(ipv6, i);
            let usable = !c.same(g) & (!working | !self.failed_gateway(&c));
            if usable {
                return Some(c);
            }
            i += 1;
        }
        None
    }

    /// Whether every default gateway of the family is judged failed.
    fn all_failed(&self, ipv6: bool) -> bool {
        let n = self.config.gateway_count(ipv6);
        let mut i = 0;
        while i < n {
            if !self.failed_gateway(&self.config.gateway(ipv6, i)) {
                return false;
            }
            i += 1;
        }
        true
    }

    /// The gateway a route through the failed `g` moves to
    /// (`IpSpec.Rerouted`, `IpSpec.Usable`): one not judged failed, else,
    /// when all have failed, any other.
    fn replacement(&self, ipv6: bool, g: &Address) -> Option<Address> {
        match self.other_gateway(ipv6, g, true) {
            Some(c) => Some(c),
            None => {
                if self.all_failed(ipv6) {
                    self.other_gateway(ipv6, g, false)
                } else {
                    None
                }
            }
        }
    }

    /// How many failed marks `g` has.
    fn marks(&self, g: &Address) -> usize {
        let mut n = 0;
        let mut i = 0;
        while i < self.failed.len() {
            let hit = match self.failed.get(i) {
                Some(f) => f.same(g),
                None => false,
            };
            if hit {
                n += 1;
            }
            i += 1;
        }
        n
    }

    /// The routes through `g`, and the octets of their change notices.
    fn routes_through(&self, g: &Address) -> (u64, u64) {
        let mut moved = 0u64;
        let mut octets = 0u64;
        let mut i = 0;
        while i < self.routes.len() {
            let (present, r) = self.route_at(i);
            if present & r.gateway.same(g) {
                moved += 1;
                octets += 1 + r.destination.octets() + r.gateway.octets();
            }
            i += 1;
        }
        (moved, octets)
    }

    /// Gateway `g` failed (RFC 1122 3.3.1.4): mark it, move every route
    /// through it to another usable default, notify the users of the moved
    /// routes, and cancel pending probes on them.
    fn gateway_failed(&mut self, g: Address) -> bool {
        let ipv6 = g.is_v6();
        let (moved, octets) = self.routes_through(&g);
        if moved as usize > Q - self.received.len() {
            return false;
        }
        // The failed list loses `g`'s old marks and gains one.
        let mark = if self.marks(&g) == 0 {
            1 + g.octets()
        } else {
            0
        };
        if (mark > 0) & self.failed.is_full() {
            return false;
        }
        if !self.fits(mark + octets) {
            return false;
        }
        self.unfail(&g);
        let _ = self.failed.push(g);
        self.storage += 1 + g.octets();
        let next = self.replacement(ipv6, &g);
        if let Some(n) = next {
            self.reroute(&g, n);
        }
        true
    }

    /// Every route through `old` now goes through `new`; each move is
    /// announced and voids the pending probes of its paths.
    pub(crate) fn reroute(&mut self, old: &Address, new: Address) {
        let mut i = 0;
        while i < self.routes.len() {
            let (present, r) = self.route_at(i);
            if present & r.gateway.same(old) & !r.gateway.same(&new) {
                self.move_route(i, r, new);
            }
            i += 1;
        }
    }

    /// The route at `at`, which is `r`, goes through `gateway` from now on.
    pub(crate) fn move_route(&mut self, at: usize, r: Route, gateway: Address) {
        let moved = Route {
            destination: r.destination,
            tos: r.tos,
            gateway,
        };
        let _ = self.routes.set(at, moved);
        let notice = Output::RouteChanged {
            destination: r.destination,
            tos: r.tos,
            gateway,
        };
        let charge = 1 + output_storage(&notice);
        if self.received.push(notice).is_ok() {
            self.storage += charge;
        }
        self.clear_probes(&r.destination, r.tos);
    }

    /// The paths of a route whose gateway changed lose their pending probe
    /// (`IpSpec.pathsAfterRoutes`).
    pub(crate) fn clear_probes(&mut self, destination: &Address, tos: u8) {
        let mut i = 0;
        while i < self.paths.len() {
            let (present, e) = self.path_at(i);
            if present & e.destination.same(destination) & (e.tos == tos) {
                let cleared = PathMtu {
                    probe_mtu: None,
                    ..e
                };
                let _ = self.paths.set(i, cleared);
            }
            i += 1;
        }
    }

    /// RFC 1122 3.4 ADVISE_DELIVPROB.
    pub(crate) fn advise(
        &mut self,
        positive: bool,
        local: Address,
        remote: Address,
        tos: u8,
    ) -> bool {
        let _ = local;
        let g = match self.route(&remote, tos) {
            Some(g) => g,
            None => return true,
        };
        if positive {
            self.unfail(&g);
            return true;
        }
        self.gateway_failed(g)
    }

    /// A link transmission failure for the current next hop of a destination.
    pub(crate) fn link_failure(&mut self, failure: LinkFailure) -> bool {
        let g = match self.route(&failure.destination, failure.tos) {
            Some(g) => g,
            None => return true,
        };
        if g.same(&failure.next_hop) {
            self.gateway_failed(g)
        } else {
            true
        }
    }

    /// A transport confirms a probe of `mtu` reached its destination
    /// (`IpSpec.ProbeSucceeded`).
    pub(crate) fn probe_succeeded(
        &mut self,
        source: Address,
        destination: Address,
        tos: u8,
        mtu: u32,
    ) -> bool {
        if !self.probe_confirms(&source, &destination, tos, mtu) {
            return self.emit(Output::RefusedSetting(mtu));
        }
        let notice = Output::PathMtuChanged(PathNotice {
            source,
            destination,
            tos: route_tos(destination.is_v6(), tos),
            mtu,
        });
        if !self.emit(notice) {
            return false;
        }
        self.raise_paths(&source, &destination, tos, mtu);
        true
    }

    /// Every path entry for the path takes the confirmed estimate.
    fn raise_paths(&mut self, source: &Address, destination: &Address, tos: u8, mtu: u32) {
        let now = self.now;
        let mut i = 0;
        while i < self.paths.len() {
            let (present, e) = self.path_at(i);
            if present & path_on(&e, source, destination, tos) {
                let raised = PathMtu {
                    mtu,
                    last_increase: Some(now),
                    probe_mtu: None,
                    ..e
                };
                let _ = self.paths.set(i, raised);
            }
            i += 1;
        }
    }

    /// Whether a path entry holds a pending probe of `mtu` above its estimate.
    fn probe_pending(&self, source: &Address, destination: &Address, tos: u8, mtu: u32) -> bool {
        let mut i = 0;
        while i < self.paths.len() {
            let hit = match self.paths.get(i) {
                Some(e) => {
                    let pending = match e.probe_mtu {
                        Some(p) => p == mtu,
                        None => false,
                    };
                    path_on(e, source, destination, tos) & pending & (e.mtu < mtu)
                }
                None => false,
            };
            if hit {
                return true;
            }
            i += 1;
        }
        false
    }

    fn probe_confirms(&self, source: &Address, destination: &Address, tos: u8, mtu: u32) -> bool {
        let ipv6 = destination.is_v6();
        if source.is_v6() != ipv6 {
            return false;
        }
        let low = if ipv6 { 1280 } else { 68 };
        let high = if ipv6 {
            self.config.mtu6
        } else {
            self.config.mtu4
        };
        if mtu < low {
            return false;
        }
        if mtu > high {
            return false;
        }
        if !self.probe_pending(source, destination, tos, mtu) {
            return false;
        }
        self.probe_allowed(source, destination, tos, true)
    }

    /// Whether the path entry `e` keeps a probe from being sent now
    /// (`IpSpec.ProbeAllowed`); with `cleared`, a probe on the path itself
    /// does not count.
    fn blocks_probe(
        &self,
        e: &PathMtu,
        source: &Address,
        destination: &Address,
        tos: u8,
        cleared: bool,
    ) -> bool {
        let ipv6 = destination.is_v6();
        let on = path_on(e, source, destination, tos);
        let counts = if ipv6 {
            on
        } else {
            !e.destination.is_v6() & e.destination.same(destination)
        };
        if !counts {
            return false;
        }
        let now = self.now;
        let error = match e.last_error {
            Some(t) => t + 300000 > now,
            None => false,
        };
        let probe = match e.last_probe {
            Some(t) => !(cleared & on) & (t + self.config.probe_interval as u64 > now),
            None => false,
        };
        let increase = match e.last_increase {
            Some(t) => !ipv6 & (t + 60000 > now),
            None => false,
        };
        error | probe | increase
    }

    /// `IpSpec.ProbeAllowed`; with `cleared`, the path's own last probe does
    /// not count.
    pub(crate) fn probe_allowed(
        &self,
        source: &Address,
        destination: &Address,
        tos: u8,
        cleared: bool,
    ) -> bool {
        let enabled = if destination.is_v6() {
            self.config.discover6
        } else {
            self.config.discover4
        };
        if !enabled {
            return false;
        }
        let mut i = 0;
        while i < self.paths.len() {
            let blocked = match self.paths.get(i) {
                Some(e) => self.blocks_probe(e, source, destination, tos, cleared),
                None => false,
            };
            if blocked {
                return false;
            }
            i += 1;
        }
        true
    }

    /// The aging notices due from the clock at `now`: how many, and their
    /// octets.
    fn aging_due(&self, now: u64) -> (usize, u64) {
        let mut notices = 0usize;
        let mut octets = 0u64;
        let mut i = 0;
        while i < self.paths.len() {
            let (present, e) = self.path_at(i);
            let size = 1 + e.source.octets() + e.destination.octets();
            if present & self.age_due_from(&e, self.now, now) {
                notices += 1;
                octets += size;
            }
            i += 1;
        }
        (notices, octets)
    }

    /// Queues the aging notice of every path due between `old` and `now`.
    fn announce_aging(&mut self, old: u64, now: u64) {
        let mut i = 0;
        while i < self.paths.len() {
            let (present, e) = self.path_at(i);
            if present & self.age_due_from(&e, old, now) {
                let notice = Output::PathMtuProbeDue(PathNotice {
                    source: e.source,
                    destination: e.destination,
                    tos: e.tos,
                    mtu: e.mtu,
                });
                let charge = 1 + output_storage(&notice);
                if self.received.push(notice).is_ok() {
                    self.storage += charge;
                }
            }
            i += 1;
        }
    }

    /// The clock moves to `now` (`IpSpec.Machine.tick`, then the drain of
    /// the reports it makes).
    pub(crate) fn tick(&mut self, now: u64) -> bool {
        if now < self.now {
            return false;
        }
        if now >= TIME_LIMIT {
            return false;
        }
        let (notices, notice_octets) = self.aging_due(now);
        let (reports, report_octets, freed) = self.due_reports(now);
        if notices > Q - self.received.len() {
            return false;
        }
        if reports > Q - self.icmp.len() {
            return false;
        }
        let added = notice_octets + report_octets;
        let after = if self.storage >= freed {
            self.storage - freed
        } else {
            0
        };
        if after > self.config.state_budget {
            return false;
        }
        if added > self.config.state_budget - after {
            return false;
        }
        // Commit. Credits refill first: the drain of the reports reads them.
        let elapsed = now - self.now;
        self.error_credit = self.refill(self.error_credit, elapsed);
        self.error_send_credit = self.refill(self.error_send_credit, elapsed);
        let old = self.now;
        self.now = now;
        self.expire_recent(now);
        self.expire_sent(now);
        self.announce_aging(old, now);
        self.expire_slots(now);
        true
    }

    /// `min(full, credit + elapsed * rate)` without overflow.
    fn refill(&self, credit: u64, elapsed: u64) -> u64 {
        let full = self.config.error_burst as u64 * 1000;
        let rate = self.config.error_rate as u64;
        if credit >= full {
            return full;
        }
        // The refill reaches `full` once `elapsed * rate` covers the gap.
        let gap = full - credit;
        if elapsed > gap / rate {
            return full;
        }
        let added = elapsed * rate;
        if added >= gap { full } else { credit + added }
    }

    fn recent_charge(&self) -> u64 {
        match self.recent.get(0) {
            Some(e) => recent_storage(e),
            None => 0,
        }
    }

    fn sent_charge(&self) -> u64 {
        match self.sent.get(0) {
            Some(p) => sent_storage(p),
            None => 0,
        }
    }

    fn recent_expired(&self, now: u64) -> bool {
        match self.recent.get(0) {
            Some(e) => e.expires <= now,
            None => false,
        }
    }

    /// Identifications whose lifetime is over are released; the oldest
    /// expire first.
    fn expire_recent(&mut self, now: u64) {
        while self.recent_expired(now) {
            let charge = self.recent_charge();
            let _ = self.recent.pop();
            self.release_storage(charge);
        }
    }

    fn sent_expired(&self, now: u64) -> bool {
        match self.sent.get(0) {
            Some(p) => p.expires <= now,
            None => false,
        }
    }

    /// Sent packets past their lifetime are released; the oldest expire first.
    fn expire_sent(&mut self, now: u64) {
        while self.sent_expired(now) {
            let charge = self.sent_charge();
            let _ = self.sent.pop();
            self.release_storage(charge);
        }
    }

    /// `IpSpec.pmtuAgeDue` from clock `old` to `now`.
    fn age_due_from(&self, e: &PathMtu, old: u64, now: u64) -> bool {
        let age = match self.config.pmtu_age {
            Some(age) => age as u64,
            None => return false,
        };
        let ipv6 = e.destination.is_v6();
        let enabled = if ipv6 {
            self.config.discover6
        } else {
            self.config.discover4
        };
        let first = if ipv6 {
            self.config.mtu6
        } else {
            self.config.mtu4
        };
        if !enabled {
            return false;
        }
        if e.mtu >= first {
            return false;
        }
        let probe = self.config.probe_interval as u64;
        let floor = if probe > 300000 { probe } else { 300000 };
        let interval = if age > floor { age } else { floor };
        let error = match e.last_error {
            Some(t) => t,
            None => 0,
        };
        let increase = match e.last_increase {
            Some(t) => t,
            None => 0,
        };
        let probed = match e.last_probe {
            Some(t) => t,
            None => 0,
        };
        let base = max3(error, increase, probed);
        let before = if old > base { old - base } else { 0 };
        let after = if now > base { now - base } else { 0 };
        before / interval < after / interval
    }

    /// For the reassemblies due at `now`: how many reports go out, the
    /// octets they add, and the octets their removal frees.
    fn due_reports(&self, now: u64) -> (usize, u64, u64) {
        let mut reports = 0usize;
        let mut added = 0u64;
        let mut freed = 0u64;
        let mut credit = self.refill(self.error_credit, now - self.now);
        let mut i = 0;
        while i < self.slots.len() {
            let (due, size, goes, octets, ipv6) = self.expiry_at(i, now, credit);
            if due {
                freed += size;
                if goes {
                    reports += 1;
                    added += octets;
                    if ipv6 {
                        credit -= 1000;
                    }
                }
            }
            i += 1;
        }
        (reports, added, freed)
    }

    /// `expiry` of the reassembly at `i`.
    fn expiry_at(&self, i: usize, now: u64, credit: u64) -> (bool, u64, bool, u64, bool) {
        match self.slots.get(i) {
            Some(r) => self.expiry(r, now, credit),
            None => (false, 0, false, 0, false),
        }
    }

    /// The Time Exceeded report of the reassembly at `at`, if it makes one.
    fn slot_report(&self, at: usize) -> Option<Report<B>> {
        match self.slots.get(at) {
            Some(r) => expiry_report(r),
            None => None,
        }
    }

    /// For a reassembly: whether it is due, its storage, whether its report
    /// goes out with error credit `credit`, the octets that report takes,
    /// and whether it is IPv6.
    fn expiry(&self, r: &Reassembly<B, F>, now: u64, credit: u64) -> (bool, u64, bool, u64, bool) {
        let due = self.slot_due(r, now);
        let size = slot_storage(r);
        let ipv6 = match r.key {
            Key::V4 { .. } => false,
            Key::V6 { .. } => true,
        };
        match expiry_report(r) {
            Some(report) => match self.error_goes(&report, credit) {
                Some(octets) => (due, size, true, octets, ipv6),
                None => (due, size, false, 0, ipv6),
            },
            None => (due, size, false, 0, ipv6),
        }
    }

    fn slot_due(&self, r: &Reassembly<B, F>, now: u64) -> bool {
        let timeout = match r.key {
            Key::V4 { .. } => self.config.timeout4 as u64,
            Key::V6 { .. } => 60000,
        };
        r.first + timeout <= now
    }

    fn slot_due_at(&self, i: usize, now: u64) -> bool {
        match self.slots.get(i) {
            Some(r) => self.slot_due(r, now),
            None => false,
        }
    }

    /// Removes the reassemblies due at `now` in order, and sends their reports.
    fn expire_slots(&mut self, now: u64) {
        let mut i = 0;
        while i < self.slots.len() {
            if self.slot_due_at(i, now) {
                self.expire_slot(i);
            } else {
                i += 1;
            }
        }
    }

    /// Removes the reassembly at `at` and sends its Time Exceeded report.
    fn expire_slot(&mut self, at: usize) {
        let charge = self.slot_charge(at);
        let report = self.slot_report(at);
        let _ = self.slots.remove(at);
        self.release_storage(charge);
        if let Some(report) = report {
            self.error_action(report);
        }
    }

    /// The source an error about `r` is sent from (`IpSpec.ErrorSource`), if any.
    pub(crate) fn error_source(&self, r: &Report<B>) -> Option<Address> {
        if !r.ipv6 {
            return match self.config.first_local4() {
                Some(a) => Some(Address::V4(a)),
                None => None,
            };
        }
        let invoked = be128(r.invoking.bytes(), 24);
        if self.config.own6(invoked) & !self.config.anycast6(invoked) {
            if config::usable_source6(&self.config.anycast6, invoked) {
                return Some(Address::V6(invoked));
            }
            return None;
        }
        match config::first_source6(&self.config) {
            Some(a) => Some(Address::V6(a)),
            None => None,
        }
    }

    /// When the report about `r` goes out with error credit `credit`, the
    /// octets its outgoing message takes (`IpSpec.ErrorAction.send`).
    pub(crate) fn error_goes(&self, r: &Report<B>, credit: u64) -> Option<u64> {
        if r.ipv6 {
            if (r.kind == 1) & !self.config.unreachable6 {
                return None;
            }
            if credit < 1000 {
                return None;
            }
        }
        match self.error_source(r) {
            Some(source) => Some(1 + 2 * source.octets() + quote_length(r)),
            None => None,
        }
    }

    /// RFC 1122 3.2.2 and RFC 4443 2.4: send an error about `r` when the rate
    /// limit, the configuration and the host's addresses allow
    /// (`IpSpec.ErrorAction`). The caller has checked it fits.
    pub(crate) fn error_action(&mut self, r: Report<B>) {
        if r.ipv6 {
            if (r.kind == 1) & !self.config.unreachable6 {
                return;
            }
            if self.error_credit < 1000 {
                return;
            }
        }
        let source = match self.error_source(&r) {
            Some(s) => s,
            None => return,
        };
        let invoking = r.invoking.bytes();
        let destination = if r.ipv6 {
            Address::V6(be128(invoking, 8))
        } else {
            Address::V4(be32(invoking, 12))
        };
        let length = quote_length(&r) as usize;
        let rest = if r.ipv6 {
            if r.kind == 4 { r.pointer } else { 0 }
        } else if r.kind == 12 {
            (r.pointer & 0xff) << 24
        } else {
            0
        };
        let start = r.invoking.span.start;
        let data = Held {
            buf: r.invoking.buf,
            span: fictionet_codec::parse::Span {
                start,
                end: start + length,
            },
        };
        let outgoing = IcmpOutgoing {
            source,
            destination,
            tos: 0,
            hop_limit: if r.ipv6 { self.hop_limit } else { self.ttl },
            message: IcmpOut {
                kind: r.kind,
                code: r.code,
                rest,
                data,
            },
            fragment: !r.ipv6,
        };
        let charge = 1 + outgoing_storage(&outgoing);
        if self.icmp.push(outgoing).is_ok() {
            self.storage += charge;
            if r.ipv6 {
                self.error_credit -= 1000;
            }
        }
    }
}

/// The storage of a held delivery: its record and its octets.
pub(crate) fn delivered_storage<B: AsRef<[u8]>>(d: &Delivered<B>) -> u64 {
    1 + delivery_storage(&d.delivery)
}

/// The storage of a reassembly: its record, key and fragments.
pub(crate) fn slot_storage<B: AsRef<[u8]>, const F: usize>(r: &Reassembly<B, F>) -> u64 {
    1 + r.key.storage() + reassembly_storage(r)
}

fn recent_storage(e: &Recent) -> u64 {
    1 + e.key.storage()
}

fn sent_storage<B: AsRef<[u8]>>(p: &Sent<B>) -> u64 {
    1 + frame_storage(&p.frame)
}

fn copy_route(r: &Route) -> Route {
    *r
}

fn copy_path(e: &PathMtu) -> PathMtu {
    *e
}

/// The largest of three times.
fn max3(a: u64, b: u64, c: u64) -> u64 {
    let ab = if a > b { a } else { b };
    if ab > c { ab } else { c }
}

/// The first own IPv6 address that is not loopback (`IpSpec.Assignable`).
fn first_assignable6(host: &Config) -> Option<u128> {
    let n = host.own6.count();
    let mut i = 0;
    while i < n {
        let a = host.own6.items[i];
        if a != LOOPBACK6 {
            return Some(a);
        }
        i += 1;
    }
    None
}

/// A placeholder address, read only where no row was found.
pub(crate) const NO_ADDRESS: Address = Address::V4(0);

/// A placeholder route, read only where no row was found.
pub(crate) const NO_ROUTE: Route = Route {
    destination: NO_ADDRESS,
    tos: 0,
    gateway: NO_ADDRESS,
};

/// A placeholder path, read only where no row was found.
pub(crate) const NO_PATH: PathMtu = PathMtu {
    source: NO_ADDRESS,
    destination: NO_ADDRESS,
    tos: 0,
    mtu: 0,
    last_error: None,
    last_increase: None,
    last_probe: None,
    probe_mtu: None,
};

/// The quote an error carries: IPv4, the invoking datagram up to 548 octets
/// (576 in all, which holds the header and eight data octets); IPv6, as much
/// as fits the minimum MTU (RFC 4443 2.4(c)).
pub(crate) fn quote_length<B: AsRef<[u8]>>(r: &Report<B>) -> u64 {
    let length = r.invoking.len();
    let cap = if r.ipv6 { 1232 } else { 548 };
    if length < cap { length } else { cap }
}

/// The Time Exceeded report a due reassembly makes (`IpSpec.expiryReport`).
fn expiry_report<B: Clone, const F: usize>(r: &Reassembly<B, F>) -> Option<Report<B>> {
    if r.abandoned {
        return None;
    }
    match &r.zero {
        Some(z) => {
            if !z.reportable {
                return None;
            }
            let ipv6 = match r.key {
                Key::V4 { .. } => false,
                Key::V6 { .. } => true,
            };
            Some(Report {
                ipv6,
                kind: if ipv6 { 3 } else { 11 },
                code: 1,
                pointer: 0,
                invoking: z.invoking.clone(),
            })
        }
        None => None,
    }
}

fn same_option_address(a: &Option<Address>, b: &Option<Address>) -> bool {
    match (a, b) {
        (Some(a), Some(b)) => a.same(b),
        (None, None) => true,
        (Some(_), None) => false,
        (None, Some(_)) => false,
    }
}

fn same_delivered<B: AsRef<[u8]>>(a: &Delivered<B>, b: &Delivered<B>) -> bool {
    same_delivery(&a.delivery, &b.delivery)
}

/// Two deliveries the spec cannot tell apart.
fn same_delivery<B: AsRef<[u8]>>(a: &Delivery<B>, b: &Delivery<B>) -> bool {
    if !a.source.same(&b.source) {
        return false;
    }
    if !a.destination.same(&b.destination) {
        return false;
    }
    if a.protocol != b.protocol {
        return false;
    }
    if a.reportable != b.reportable {
        return false;
    }
    if !same_option_address(&a.spec_dest, &b.spec_dest) {
        return false;
    }
    if !crate::wire::same_bytes(a.header.bytes(), b.header.bytes()) {
        return false;
    }
    if !crate::wire::same_bytes(a.payload.bytes(), b.payload.bytes()) {
        return false;
    }
    crate::wire::same_bytes(a.invoking.bytes(), b.invoking.bytes())
}
