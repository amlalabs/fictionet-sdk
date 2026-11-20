//! The engine state (`IpSpec.Machine`), its construction (`IpSpec.Initial`)
//! and the steps that do not read packets: settings, queries, route and
//! Path MTU advice, the clock, and the queue drains.

use fictionet_core::Stream;
use fictionet_core::{Deque, Queue};

use crate::buffer::Buffer;
use crate::config::{self, Config, LOOPBACK6};
use crate::send::sent_storage;
use crate::types::{Chain, END, Held, LinkCast, Links, Rows};
use crate::wire::{be32, be128, byte_at};
use fictionet_core::net::Address;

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

/// How much of the invoking datagram an IPv4 error quotes
/// (`IpSpec.ErrorAction.send`). An IPv6 error always quotes what fits the
/// minimum MTU (RFC 4443 2.4(c)).
#[derive(Clone, Copy)]
pub(crate) enum Quote {
    /// The datagram up to 548 octets, 576 in all (RFC 1122 3.2.2).
    Longest,
    /// Its header and first eight data octets (RFC 792), the least allowed.
    Shortest,
}

/// What removing a due reassembly sends (`IpSpec.Machine.tick`,
/// `IpSpec.Machine.expire`): its Time Exceeded report with that quote, or
/// nothing.
#[derive(Clone, Copy)]
pub(crate) enum Reports {
    Send(Quote),
    Silent,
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

/// A send (`StackBoundary.IpSend`).
pub struct Send<B> {
    pub source: Address,
    pub destination: Address,
    pub protocol: u8,
    pub tos: u8,
    pub hop_limit: Option<u8>,
    pub dont_fragment: bool,
    /// The IPv4 options to send (RFC 791 3.1), as they go on the wire.
    pub options: Held<B>,
    pub payload: Held<B>,
    pub receiver_limit: Option<u32>,
    pub initializing: bool,
}

impl<B: AsRef<[u8]>> Send<B> {
    /// The same request with both ranges cut to their buffers
    /// (`Held::clipped`): the engine takes any range the caller gives.
    fn clipped(self) -> Self {
        Send {
            source: self.source,
            destination: self.destination,
            protocol: self.protocol,
            tos: self.tos,
            hop_limit: self.hop_limit,
            dont_fragment: self.dont_fragment,
            options: self.options.clipped(),
            payload: self.payload.clipped(),
            receiver_limit: self.receiver_limit,
            initializing: self.initializing,
        }
    }
}

/// The name of a delivery handed up: its row in the delivery table and its
/// serial, the number of deliveries handed up before it. No two deliveries
/// of one engine share a serial, so a handle names its own delivery while
/// that delivery is outstanding, and nothing after.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Handle {
    pub(crate) row: usize,
    pub(crate) serial: u64,
}

/// An item of the upper queue. A delivery is kept once: in the delivery
/// table, in the row its handle names, or, once the transport has released
/// it before taking it, among the parked deliveries. Any other output is
/// the oldest of `outputs`.
#[derive(Clone, Copy)]
pub(crate) enum Pending {
    Deliver(Handle),
    Out,
}

/// What the engine hands up (`IpSpec.Output`).
#[repr(C, u128)]
pub enum Output<B> {
    Ipsec(Delivery<B>),
    /// `handle` names the delivery when the transport releases it.
    Deliver(Delivery<B>, Handle),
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
    /// The IPv4 options it goes with (an Echo Reply's reflected ones).
    pub options: Held<B>,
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

/// One received fragment, kept as a range of its packet. `arrival` counts
/// the fragments of its reassembly that came before it.
pub struct Fragment<B> {
    pub start: u32,
    pub more: bool,
    pub ecn: u8,
    pub arrival: u32,
    pub data: Held<B>,
}

/// What the offset-zero fragment brings (`IpSpec.Zero`). For IPv6 the
/// header's octet at `next_header_field` reads as `next_header`.
pub struct Zero<B> {
    pub header: Held<B>,
    pub next_header_field: u32,
    pub next_header: u8,
    pub invoking: Held<B>,
    pub reportable: bool,
    pub link_group: bool,
}

/// One datagram in reassembly (`IpSpec.Reassembly`). Its fragments are the
/// chain `fragments` in the engine's fragment table, sorted by where they
/// start; `held` is their storage (a record and its octets each).
pub struct Reassembly<B> {
    pub key: Key,
    pub first: u64,
    pub fragments: Chain,
    pub held: u64,
    pub last: Option<u32>,
    pub zero: Option<Zero<B>>,
    pub abandoned: bool,
}

/// A packet sent, kept for checking later Path MTU reports (`IpSpec.SentPacket`).
pub struct Sent<B> {
    pub ipv6: bool,
    pub head: [u8; 72],
    pub head_len: u8,
    pub body: Held<B>,
    /// When it was sent; it is released two MDLs later (`Config::sent_life`).
    pub at: u64,
}

/// An identification in use (`IpSpec.Machine.recent`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Recent {
    pub key: Key,
    /// When the identification was taken; it is released one MDL later.
    pub at: u64,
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
    /// A Path MTU probe of `mtu` octets (`Message.probe`).
    Probe(Send<B>, u32),
    /// The transport has no listener for the delivery with this handle; the
    /// link metadata is that of the packet it came in (`Message.portUnreachable4`).
    PortUnreachable4(Handle, LinkCast),
    PortUnreachable6(Handle, bool),
    /// The transport consumed the delivery with this handle.
    ReleaseDelivery(Handle),
    /// A Redirect from a trusted protocol service (`Message.redirect`).
    Redirect {
        sender: Address,
        destination: Address,
        tos: Option<u8>,
        gateway: Address,
    },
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
    /// The stream non-atomic IPv4 Identifications are drawn from
    /// (`Config::id_seed`). It moves on only when a datagram goes out.
    pub(crate) ids: Stream,
    pub(crate) error_credit: u64,
    pub(crate) error_send_credit: u64,
    /// The upper queue (`IpSpec.Machine.received`), oldest first.
    pub(crate) received: Queue<Pending, Q>,
    /// The outputs other than deliveries, in the order of their `Out` items.
    pub(crate) outputs: Queue<Output<B>, Q>,
    pub(crate) transmitted: Queue<Frame<B>, Q>,
    pub(crate) icmp: Deque<IcmpOutgoing<B>, Q>,
    /// Outstanding deliveries, oldest first along `delivered_chain`. A
    /// delivery's handle is its row and its serial (`serials`).
    pub(crate) delivered: Links<Delivery<B>, Q>,
    pub(crate) delivered_chain: Chain,
    /// The serial of the delivery each row of `delivered` holds or last held.
    pub(crate) serials: [u64; Q],
    /// The storage of the delivery each row of `delivered` holds
    /// (`delivered_storage`), kept when it is made.
    pub(crate) charges: [u64; Q],
    /// The serial the next delivery gets: the count made so far. At
    /// `u64::MAX` no delivery is made (the engine's machine limit).
    pub(crate) next_serial: u64,
    /// The count of deliveries taken from the upper queue. Deliveries go
    /// into the queue in the order of their serials and come out in that
    /// order, so the ones waiting there are those from serial `handed` up
    /// to `next_serial`: at most `Q`, one after another.
    pub(crate) handed: u64,
    /// Deliveries the transport released while they waited in the upper
    /// queue, each at its serial modulo `Q`. Waiting serials are fewer than
    /// `Q` apart, so no two share a slot.
    pub(crate) parked: [Option<Delivery<B>>; Q],
    /// Reassemblies, in the spec's order along `slot_chain`.
    pub(crate) slots: Links<Reassembly<B>, S>,
    pub(crate) slot_chain: Chain,
    /// The fragments of every reassembly.
    pub(crate) fragments: Links<Fragment<B>, F>,
    /// The Identifications in use, oldest first (`IpSpec.Machine.recent`).
    pub(crate) recent: Deque<Recent, H>,
    /// Where each bucket of Identifications was last taken in `recent`.
    pub(crate) id_stamps: IdStamps<H>,
    pub(crate) sent: Deque<Sent<B>, H>,
    pub(crate) paths: Rows<PathMtu, H>,
    pub(crate) routes: Rows<Route, H>,
    pub(crate) failed: Rows<Address, H>,
    pub(crate) config: Config,
}

/// The buckets of Identifications `IdStamps` keeps for each row of the
/// history.
pub(crate) const ID_LANES: usize = 16;

/// The bucket of Identification `id` is row `id_row` and lane `id_lane` of
/// `IdStamps::last`, for `H` above zero. Values that differ modulo
/// `ID_LANES * H` have different buckets.
pub(crate) fn id_row<const H: usize>(id: u16) -> usize {
    id as usize % H
}

/// The lane of Identification `id`'s bucket (`id_row`).
pub(crate) fn id_lane<const H: usize>(id: u16) -> usize {
    (id as usize / H) % ID_LANES
}

/// Where each bucket of Identifications (`id_row`) was last taken in the
/// history (RFC 6864 4.3). Every row the history takes gets the next
/// serial, modulo 2^16; `last` holds, for each bucket, the serial of the
/// newest row with an IPv4 key in it. While the history holds fewer than
/// 65536 rows, a bucket whose serial is not among the rows held is held by
/// no row, so a first draw is checked in one look, and a row leaving the
/// history changes nothing here. With `ID_LANES` buckets per row of the
/// history, a random value finds its bucket held at most `1 / ID_LANES` of
/// the time.
pub struct IdStamps<const H: usize> {
    pub(crate) last: [[u16; ID_LANES]; H],
    /// The serial of the next row.
    pub(crate) next: u16,
}

/// Whether `life` has passed since `at` by the clock `now`: `at + life <=
/// now`, computed without adding to a time, so every 64-bit clock works.
pub(crate) fn passed(at: u64, life: u64, now: u64) -> bool {
    if at > now { false } else { now - at >= life }
}

/// Puts `item` at the back of a history ring; when the ring is full its
/// oldest item goes first and is handed back (`IpSpec.Machine.record` keeps
/// the newest `historyRows`). Only a ring with no slot hands `item` back.
pub(crate) fn push_over<T, const N: usize>(ring: &mut Deque<T, N>, item: T) -> Option<T> {
    let evicted = if ring.len() >= N {
        ring.pop_front()
    } else {
        None
    };
    match ring.push_back(item) {
        Ok(()) => evicted,
        Err(item) => Some(item),
    }
}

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
        Output::Refused(r) => {
            r.source.octets() + r.destination.octets() + r.options.len() + r.payload.len()
        }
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
    o.source.octets() + o.destination.octets() + o.options.len() + o.message.data.len()
}

pub(crate) fn reassembly_storage<B: AsRef<[u8]>>(r: &Reassembly<B>) -> u64 {
    match &r.zero {
        Some(z) => r.held + z.header.len() + z.invoking.len(),
        None => r.held,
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

    /// Whether `sender` and `g` are both on the network of one of the
    /// host's addresses, the same one (`IpSpec.sameNet4`, its mask).
    pub(crate) fn shares_local_net4(&self, sender: u32, g: u32) -> bool {
        let n = self.local4.count();
        let mut i = 0;
        while i < n {
            let a = self.local4.items[i].address;
            if self.same_net4(a, sender) & self.same_net4(a, g) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// The on-link clause of `IpSpec.RedirectValid`: an IPv4 Redirect's new
    /// gateway is on the connected network the Redirect arrived through,
    /// which is the network its sender is on (RFC 1122 3.2.2.2); the link
    /// service checks an IPv6 target (RFC 4861 8.1).
    pub(crate) fn redirect_on_net(&self, sender: &Address, gateway: &Address) -> bool {
        match gateway {
            Address::V4(g) => match sender {
                Address::V4(s) => self.shares_local_net4(*s, *g),
                Address::V6(_) => false,
            },
            Address::V6(_) => true,
        }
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
    /// breaks a limit of the RFCs (`IpSpec.Config.Valid`) or a table has more
    /// than `END` rows.
    pub fn new(host: Config, now: u64) -> Option<Self> {
        if !config::valid(&host, S, Q, F, H) {
            return None;
        }
        // Row numbers lie below `END`, which marks no row.
        if Q > END {
            return None;
        }
        if S > END {
            return None;
        }
        if F > END {
            return None;
        }
        let credit = host.error_burst as u64 * 1000;
        Some(Self {
            now,
            storage: 0,
            ttl: host.default_ttl,
            hop_limit: host.default_hop_limit,
            ids: Stream::new(host.id_seed),
            error_credit: credit,
            error_send_credit: credit,
            received: Queue::new(),
            outputs: Queue::new(),
            transmitted: Queue::new(),
            icmp: Deque::new(),
            delivered: Links::new(),
            delivered_chain: Chain::EMPTY,
            serials: [0; Q],
            charges: [0; Q],
            next_serial: 0,
            handed: 0,
            parked: core::array::from_fn(|_| None),
            slots: Links::new(),
            slot_chain: Chain::EMPTY,
            fragments: Links::new(),
            recent: Deque::new(),
            id_stamps: IdStamps {
                last: [[0; ID_LANES]; H],
                next: 0,
            },
            sent: Deque::new(),
            paths: Rows::new(),
            routes: Rows::new(),
            failed: Rows::new(),
            config: host,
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

    /// Hands up the oldest output (`takeReceived`). Inlined into the
    /// transport that takes it, so the output is built where the caller
    /// keeps it rather than returned through memory its copy would wait on.
    #[inline(always)]
    pub fn take_received(&mut self) -> Option<Output<B>> {
        let handle = match self.received.pop() {
            Some(Pending::Deliver(handle)) => handle,
            Some(Pending::Out) => {
                return match self.outputs.pop() {
                    Some(o) => {
                        let charge = 1 + output_storage(&o);
                        self.release_storage(charge);
                        Some(o)
                    }
                    None => None,
                };
            }
            None => return None,
        };
        self.handed = handle.serial + 1;
        let row = self.delivered_at(handle);
        if row < Q {
            // Still outstanding: the table keeps it and hands up a clone.
            let d = match self.delivered.get(row) {
                Some(d) => d.clone(),
                None => return None,
            };
            let charge = self.charges[row];
            self.release_storage(charge);
            return Some(Output::Deliver(d, handle));
        }
        // Released before it was taken: it goes up from its parking slot.
        match self.parked[parking(handle.serial, Q)].take() {
            Some(d) => {
                let charge = delivered_storage(&d);
                self.release_storage(charge);
                Some(Output::Deliver(d, handle))
            }
            None => None,
        }
    }

    /// Hands the oldest frame to the link (`takeTransmitted`).
    /// Inlined into the link that takes it, as `take_received` is.
    #[inline(always)]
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
        self.emit_freeing(o, END)
    }

    /// Queues one output for the upper layer once the reassembly in row
    /// `release` (if any) is removed, when that fits. Changes nothing
    /// otherwise.
    pub(crate) fn emit_freeing(&mut self, o: Output<B>, release: usize) -> bool {
        let charge = 1 + output_storage(&o);
        if self.received.len() >= Q {
            return false;
        }
        if !self.fits_after(charge, self.slot_charge(release)) {
            return false;
        }
        self.free_slot(release);
        if self.hand_up(o) {
            self.storage += charge;
            true
        } else {
            false
        }
    }

    /// Puts an output other than a delivery last in the upper queue.
    /// Returns whether it went: not when the queue is full.
    pub(crate) fn hand_up(&mut self, o: Output<B>) -> bool {
        if self.received.len() >= Q {
            return false;
        }
        match self.outputs.push(o) {
            Ok(()) => {}
            Err(_) => return false,
        }
        let _ = self.received.push(Pending::Out);
        true
    }

    /// Takes one message. Returns whether it was taken: when it was not, the
    /// engine is as it was (busy, or an input the engine does not take).
    /// Only the dispatch, inlined into the caller (the layer's conversion
    /// from its link and request types, or a driver): the message's fields
    /// then reach their handler in registers, not through a copy of the
    /// message. The handlers stay out of line.
    #[inline(always)]
    pub fn step(&mut self, message: Message<B>) -> bool {
        match message {
            // Every delivery takes a serial (`Handle`); with none left, a
            // received packet is not taken and nothing changes.
            Message::Packet4(bytes, link) => {
                if self.next_serial == u64::MAX {
                    return false;
                }
                self.packet4(bytes, link)
            }
            Message::Packet6(bytes, group) => {
                if self.next_serial == u64::MAX {
                    return false;
                }
                self.packet6(bytes, group)
            }
            Message::LinkFailure(failure) => self.link_failure(failure),
            Message::Tick(now) => self.tick(now),
            Message::Send(request) => self.send(request.clipped()),
            Message::Probe(request, mtu) => self.probe(request.clipped(), mtu),
            Message::PortUnreachable4(handle, link) => self.port_unreachable4(handle, link),
            Message::PortUnreachable6(handle, group) => self.port_unreachable6(handle, group),
            Message::ReleaseDelivery(handle) => self.release(handle),
            Message::Redirect {
                sender,
                destination,
                tos,
                gateway,
            } => self.redirect(sender, destination, tos, gateway),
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

    /// EMTU_S for IPv6 (`IpSpec.emtuS6`). RFC 8201 1: "Nodes not
    /// implementing Path MTU Discovery must use the IPv6 minimum link MTU
    /// ... as the maximum packet size", whatever the destination.
    pub(crate) fn emtu_s6(&self, source: u128, destination: u128) -> u64 {
        match self.known_mtu(&Address::V6(source), &Address::V6(destination), 0) {
            Some(v) => v as u64,
            None => {
                if self.config.discover6 {
                    self.config.mtu6 as u64
                } else {
                    1280
                }
            }
        }
    }

    /// RFC 1122 3.3.3 and 3.4 GET_MAXSIZES(local, remote, TOS)
    /// (`IpSpec.maxSizes`): MMS_R and MMS_S for the pair, read without a
    /// step, as a transport asks (UDP's `Ip::max_sizes`). Addresses of
    /// different families have no sizes.
    pub fn max_sizes(&self, local: &Address, remote: &Address, tos: u8) -> (u64, u64) {
        match (local, remote) {
            (Address::V4(l), Address::V4(r)) => self.sizes4(*l, *r, tos),
            (Address::V6(l), Address::V6(r)) => self.sizes6(*l, *r),
            (Address::V4(_), Address::V6(_)) => (0, 0),
            (Address::V6(_), Address::V4(_)) => (0, 0),
        }
    }

    /// RFC 1122 3.3.4.2 and 3.4 GET_SRCADDR(remote, TOS)
    /// (`IpSpec.SourceChoice`): a local address of the remote's family, read
    /// without a step (UDP's `Ip::source`).
    pub fn source(&self, remote: &Address, tos: u8) -> Option<Address> {
        let _ = tos;
        match remote {
            Address::V4(_) => match self.config.first_local4() {
                Some(a) => Some(Address::V4(a)),
                None => None,
            },
            Address::V6(_) => match first_assignable6(&self.config) {
                Some(a) => Some(Address::V6(a)),
                None => None,
            },
        }
    }

    /// Whether `address` is one of this host's unicast addresses (UDP's
    /// `Ip::is_local`).
    pub fn is_local(&self, address: &Address) -> bool {
        match address {
            Address::V4(a) => self.config.local4(*a),
            Address::V6(a) => self.config.own6(*a) & !self.config.anycast6(*a),
        }
    }

    /// MMS_R and MMS_S for IPv4 (`IpSpec.maxSizes`, `ipv6` false).
    fn sizes4(&self, source: u32, destination: u32, tos: u8) -> (u64, u64) {
        let limit = self.config.limit4();
        let emtu = self.emtu_s4(source, destination, tos);
        let send = if emtu < 65535 { emtu } else { 65535 };
        let receive = if limit > 20 { limit - 20 } else { 0 };
        let send = if send > 20 { send - 20 } else { 0 };
        (receive, send)
    }

    /// MMS_R and MMS_S for IPv6 (`IpSpec.maxSizes`, `ipv6` true).
    fn sizes6(&self, source: u128, destination: u128) -> (u64, u64) {
        let receive = max_message6(self.config.emtu6 as u64);
        let send = max_message6(self.emtu_s6(source, destination));
        (receive, send)
    }

    /// RFC 1122 3.3.3 and 3.4 GET_MAXSIZES for IPv4, as a message.
    pub(crate) fn max_sizes4(&mut self, source: u32, destination: u32, tos: u8) -> bool {
        let sizes = self.sizes4(source, destination, tos);
        self.emit(Output::Sizes {
            receive: sizes.0,
            send: sizes.1,
        })
    }

    /// GET_MAXSIZES for IPv6, as a message.
    pub(crate) fn max_sizes6(&mut self, source: u128, destination: u128, tos: u8) -> bool {
        let _ = tos;
        let sizes = self.sizes6(source, destination);
        self.emit(Output::Sizes {
            receive: sizes.0,
            send: sizes.1,
        })
    }

    /// RFC 1122 3.3.4.2 and 3.4 GET_SRCADDR for IPv4, as a message: the
    /// first host address.
    pub(crate) fn source_for4(&mut self, remote: u32, tos: u8) -> bool {
        let choice = self.source(&Address::V4(remote), tos);
        self.emit(Output::Source(choice))
    }

    /// GET_SRCADDR for IPv6, as a message: the first own address that is
    /// not loopback.
    pub(crate) fn source_for6(&mut self, remote: u128, tos: u8) -> bool {
        let choice = self.source(&Address::V6(remote), tos);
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

    /// The row of the outstanding delivery `handle` names, or `END`: the
    /// handle's row, when it holds a delivery with the handle's serial.
    pub(crate) fn delivered_at(&self, handle: Handle) -> usize {
        let row = handle.row;
        if row >= Q {
            return END;
        }
        let held = self.delivered.get(row).is_some();
        if !held {
            return END;
        }
        if self.serials[row] != handle.serial {
            return END;
        }
        row
    }

    /// The transport consumed a delivery (`releaseDelivery`): the one its
    /// handle names goes.
    pub(crate) fn release(&mut self, handle: Handle) -> bool {
        let row = self.delivered_at(handle);
        if row >= Q {
            return false;
        }
        self.forget(row);
        true
    }

    /// The storage of the held delivery in row `row`.
    pub(crate) fn delivered_charge(&self, row: usize) -> u64 {
        match self.delivered.get(row) {
            Some(_) => self.charges[row],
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

    /// The storage of the reassembly in row `row` (none: zero).
    pub(crate) fn slot_charge(&self, row: usize) -> u64 {
        match self.slots.get(row) {
            Some(r) => slot_storage(r),
            None => 0,
        }
    }

    /// Forgets the held delivery in row `row` and frees its storage. One
    /// still waiting in the upper queue (its serial not yet handed up) is
    /// parked there until it is taken.
    pub(crate) fn forget(&mut self, row: usize) {
        if row >= Q {
            return;
        }
        let charge = self.delivered_charge(row);
        let serial = self.serials[row];
        let mut chain = self.delivered_chain;
        if serial >= self.handed {
            let kept = self.delivered.remove(&mut chain, row);
            self.parked[parking(serial, Q)] = kept;
        } else {
            let _ = self.delivered.delete(&mut chain, row);
        }
        self.delivered_chain = chain;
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

    /// Whether every default gateway of the family other than `g` is judged
    /// failed: once `g` is marked, every default has failed.
    fn others_failed(&self, ipv6: bool, g: &Address) -> bool {
        let n = self.config.gateway_count(ipv6);
        let mut i = 0;
        while i < n {
            let c = self.config.gateway(ipv6, i);
            if !c.same(g) & !self.failed_gateway(&c) {
                return false;
            }
            i += 1;
        }
        true
    }

    /// The gateway a route through the failed `g` moves to
    /// (`IpSpec.Rerouted`, `IpSpec.Usable`, judged as if `g` were already
    /// marked failed): one not judged failed, else, when all have failed,
    /// any other.
    fn replacement(&self, ipv6: bool, g: &Address) -> Option<Address> {
        match self.other_gateway(ipv6, g, true) {
            Some(c) => Some(c),
            None => {
                if self.others_failed(ipv6, g) {
                    self.other_gateway(ipv6, g, false)
                } else {
                    None
                }
            }
        }
    }

    /// How many failed marks `g` has.
    pub(crate) fn marks(&self, g: &Address) -> usize {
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
    /// routes, and cancel pending probes on them. With no other default
    /// the routes stay and no notice is queued, so none is charged.
    fn gateway_failed(&mut self, g: Address) -> bool {
        let ipv6 = g.is_v6();
        let next = self.replacement(ipv6, &g);
        let charged = match next {
            Some(_) => self.routes_through(&g),
            None => (0, 0),
        };
        let moved = charged.0;
        let octets = charged.1;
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
        // The two charges are tested one after the other: their sum could
        // pass `u64::MAX` on a host whose budget is near it.
        if !self.fits(octets) {
            return false;
        }
        if mark > self.config.state_budget - self.storage - octets {
            return false;
        }
        self.unfail(&g);
        let _ = self.failed.push(g);
        self.storage += 1 + g.octets();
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
        if self.hand_up(notice) {
            self.storage += charge;
        }
        self.clear_probes(&r);
    }

    /// The paths of a route whose gateway changed lose their pending probe
    /// (`IpSpec.pathsAfterRoutes`): those the route is for (`Route.on`, so
    /// an IPv6 path matches its route whatever its TOS, RFC 8201 5.2).
    pub(crate) fn clear_probes(&mut self, r: &Route) {
        let mut i = 0;
        while i < self.paths.len() {
            let (present, e) = self.path_at(i);
            if present & route_on(r, &e.destination, e.tos) {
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
            Some(t) => !passed(t, 300000, now),
            None => false,
        };
        let probe = match e.last_probe {
            Some(t) => !(cleared & on) & !passed(t, self.config.probe_interval as u64, now),
            None => false,
        };
        let increase = match e.last_increase {
            Some(t) => !ipv6 & !passed(t, 60000, now),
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
    fn aging_due(&self, now: u64) -> Notices {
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
        Notices { notices, octets }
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
                if self.hand_up(notice) {
                    self.storage += charge;
                }
            }
            i += 1;
        }
    }

    /// The clock moves to `now` (`IpSpec.Machine.tick`, then the drain of
    /// the reports it makes). Never refused for a clock that moves forward:
    /// when the reports and notices do not fit even with the shortest
    /// quotes, the clock still moves and everything due is released, with
    /// nothing queued (`Transition.tickFull`, `IpSpec.Machine.expire`).
    pub(crate) fn tick(&mut self, now: u64) -> bool {
        if now < self.now {
            return false;
        }
        // The histories go first: what fits is decided with the storage
        // they free (`Machine.tick` releases them before anything is queued).
        self.expire_recent(now);
        self.expire_sent(now);
        let aging = self.aging_due(now);
        let reports = self.tick_reports(now, aging);
        // Credits refill first: the drain of the reports reads them.
        let elapsed = now - self.now;
        self.error_credit = self.refill(self.error_credit, elapsed);
        self.error_send_credit = self.refill(self.error_send_credit, elapsed);
        let old = self.now;
        self.now = now;
        // The due reassemblies go first: each report is no larger than the
        // reassembly it replaces (its quote is a prefix of the kept
        // datagram), so the storage never rises above where it was until the
        // notices, which the preflight fits in what is left.
        self.expire_slots(now, reports);
        match reports {
            Reports::Send(_) => self.announce_aging(old, now),
            Reports::Silent => {}
        }
        true
    }

    /// What a tick to `now` sends for its due reassemblies, with the aging
    /// notices `aging` (`Transition.tick` with the longest quotes that fit,
    /// else `tickFull`): the longest quotes when the reports and notices fit
    /// with them, else the shortest when those fit, else nothing. The
    /// shortest are sized only when the longest do not fit.
    fn tick_reports(&self, now: u64, aging: Notices) -> Reports {
        let long = self.due_reports(now, Quote::Longest);
        let notice_rows = aging.notices <= Q - self.received.len();
        let report_rows = long.reports <= Q - self.icmp.len();
        if !(notice_rows & report_rows) {
            return Reports::Silent;
        }
        if self.fits_after(aging.octets + long.added, long.freed) {
            return Reports::Send(Quote::Longest);
        }
        let shortest = self.due_reports(now, Quote::Shortest);
        if self.fits_after(aging.octets + shortest.added, shortest.freed) {
            Reports::Send(Quote::Shortest)
        } else {
            Reports::Silent
        }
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

    /// Identifications stay taken one MDL (RFC 6864 4.3).
    fn recent_expired(&self, now: u64) -> bool {
        match self.recent.get(0) {
            Some(e) => passed(e.at, self.config.mdl(), now),
            None => false,
        }
    }

    /// Identifications whose lifetime is over are released; the oldest
    /// expire first.
    fn expire_recent(&mut self, now: u64) {
        while self.recent_expired(now) {
            let charge = self.recent_charge();
            let _ = self.recent.pop_front();
            self.release_storage(charge);
        }
    }

    /// Stamps the row `recent` has just taken with key `key`: the row's
    /// serial becomes the newest of its bucket when the key is IPv4.
    pub(crate) fn stamp_id(&mut self, key: &Key) {
        if let Key::V4 { id, .. } = key {
            if H > 0 {
                let row = id_row::<H>(*id);
                let lane = id_lane::<H>(*id);
                self.id_stamps.last[row][lane] = self.id_stamps.next;
            }
        }
        self.id_stamps.next = self.id_stamps.next.wrapping_add(1);
    }

    fn sent_expired(&self, now: u64) -> bool {
        match self.sent.get(0) {
            Some(p) => passed(p.at, self.config.sent_life(), now),
            None => false,
        }
    }

    /// Sent packets past their lifetime are released; the oldest expire first.
    fn expire_sent(&mut self, now: u64) {
        while self.sent_expired(now) {
            let charge = self.sent_charge();
            let _ = self.sent.pop_front();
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
    /// octets they add with the quotes `quote` says, and the octets their
    /// removal frees.
    fn due_reports(&self, now: u64, quote: Quote) -> DueReports {
        let mut reports = 0usize;
        let mut added = 0u64;
        let mut freed = 0u64;
        let mut credit = self.refill(self.error_credit, now - self.now);
        let mut row = self.slot_chain.head;
        let mut k = 0;
        while k < self.slot_chain.len {
            let e = self.expiry_at(row, now, credit, quote);
            if e.due {
                freed += e.size;
                if e.goes {
                    reports += 1;
                    added += e.octets;
                    if e.ipv6 {
                        credit -= 1000;
                    }
                }
            }
            row = self.slots.next(row);
            k += 1;
        }
        DueReports {
            reports,
            added,
            freed,
        }
    }

    /// `expiry` of the reassembly in row `row`.
    fn expiry_at(&self, row: usize, now: u64, credit: u64, quote: Quote) -> Expiry {
        match self.slots.get(row) {
            Some(r) => self.expiry(r, now, credit, quote),
            None => NO_EXPIRY,
        }
    }

    /// The Time Exceeded report of the reassembly in row `row`, if it makes one.
    fn slot_report(&self, row: usize) -> Option<Report<B>> {
        match self.slots.get(row) {
            Some(r) => expiry_report(r),
            None => None,
        }
    }

    /// For a reassembly due at `now`: its storage, whether its report
    /// goes out with error credit `credit`, the octets that report takes,
    /// and whether it is IPv6. A reassembly not due gives `NO_EXPIRY`.
    fn expiry(&self, r: &Reassembly<B>, now: u64, credit: u64, quote: Quote) -> Expiry {
        let due = self.slot_due(r, now);
        if !due {
            return NO_EXPIRY;
        }
        let size = slot_storage(r);
        let ipv6 = match r.key {
            Key::V4 { .. } => false,
            Key::V6 { .. } => true,
        };
        let octets = match expiry_report(r) {
            Some(report) => self.error_goes(&report, credit, quote),
            None => None,
        };
        match octets {
            Some(octets) => Expiry {
                due,
                size,
                goes: true,
                octets,
                ipv6,
            },
            None => Expiry {
                due,
                size,
                goes: false,
                octets: 0,
                ipv6,
            },
        }
    }

    fn slot_due(&self, r: &Reassembly<B>, now: u64) -> bool {
        let timeout = match r.key {
            Key::V4 { .. } => self.config.timeout4 as u64,
            Key::V6 { .. } => 60000,
        };
        passed(r.first, timeout, now)
    }

    fn slot_due_at(&self, row: usize, now: u64) -> bool {
        match self.slots.get(row) {
            Some(r) => self.slot_due(r, now),
            None => false,
        }
    }

    /// Removes the reassemblies due at `now` in order, each sending what
    /// `reports` says.
    fn expire_slots(&mut self, now: u64, reports: Reports) {
        let mut row = self.slot_chain.head;
        let mut k = 0;
        let n = self.slot_chain.len;
        while k < n {
            let next = self.slots.next(row);
            if self.slot_due_at(row, now) {
                self.expire_slot(row, reports);
            }
            row = next;
            k += 1;
        }
    }

    /// Removes the reassembly in row `row`; with `Reports::Send`, sends its
    /// Time Exceeded report with that quote.
    fn expire_slot(&mut self, row: usize, reports: Reports) {
        let quote = match reports {
            Reports::Send(quote) => quote,
            Reports::Silent => {
                self.free_slot(row);
                return;
            }
        };
        let report = self.slot_report(row);
        self.free_slot(row);
        if let Some(report) = report {
            self.error_action(report, quote);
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
    pub(crate) fn error_goes(&self, r: &Report<B>, credit: u64, quote: Quote) -> Option<u64> {
        if r.ipv6 {
            if (r.kind == 1) & !self.config.unreachable6 {
                return None;
            }
            if credit < 1000 {
                return None;
            }
        }
        match self.error_source(r) {
            Some(source) => Some(1 + 2 * source.octets() + quote_length(r, quote)),
            None => None,
        }
    }

    /// RFC 1122 3.2.2 and RFC 4443 2.4: send an error about `r` when the rate
    /// limit, the configuration and the host's addresses allow
    /// (`IpSpec.ErrorAction`). The caller has checked it fits.
    pub(crate) fn error_action(&mut self, r: Report<B>, quote: Quote) {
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
        let length = quote_length(&r, quote) as usize;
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
            options: Held {
                buf: data.buf.clone(),
                span: fictionet_codec::parse::Span { start: 0, end: 0 },
            },
            message: error_message(r.ipv6, r.kind, r.code, r.pointer, data),
            fragment: !r.ipv6,
        };
        let charge = 1 + outgoing_storage(&outgoing);
        if self.icmp.push_back(outgoing).is_ok() {
            self.storage += charge;
            if r.ipv6 {
                self.error_credit -= 1000;
            }
        }
    }
}

/// The message an error report carries, quoting `data`
/// (`IpSpec.errorMessage`). The types are RFC 792's and RFC 4443 3's; a
/// kind the spec does not name is a Parameter Problem, as there.
fn error_message<B>(ipv6: bool, kind: u8, code: u8, pointer: u32, data: Held<B>) -> IcmpOut<B> {
    if ipv6 {
        match kind {
            1 | 3 => IcmpOut {
                kind,
                code,
                rest: 0,
                data,
            },
            // RFC 4443 3.2: code 0, the next-hop MTU in the second word.
            2 => IcmpOut {
                kind: 2,
                code: 0,
                rest: pointer,
                data,
            },
            // RFC 4443 3.4: the pointer in the second word.
            _ => IcmpOut {
                kind: 4,
                code,
                rest: pointer,
                data,
            },
        }
    } else {
        match kind {
            // RFC 1191 4: Fragmentation Needed carries the next-hop MTU in
            // the low 16 bits; the other codes leave the word zero.
            3 => IcmpOut {
                kind: 3,
                code,
                rest: if code == 4 { pointer & 0xffff } else { 0 },
                data,
            },
            11 => IcmpOut {
                kind: 11,
                code,
                rest: 0,
                data,
            },
            // RFC 792: the pointer in the first octet of the second word.
            _ => IcmpOut {
                kind: 12,
                code,
                rest: (pointer & 0xff) << 24,
                data,
            },
        }
    }
}

/// The storage of a held delivery: its record and its octets.
pub(crate) fn delivered_storage<B: AsRef<[u8]>>(d: &Delivery<B>) -> u64 {
    1 + delivery_storage(d)
}

/// The parking slot of the delivery with serial `serial`, of `rows` slots.
pub(crate) fn parking(serial: u64, rows: usize) -> usize {
    if rows == 0 {
        return 0;
    }
    (serial % rows as u64) as usize
}

/// The storage of a reassembly: its record, key and fragments.
pub(crate) fn slot_storage<B: AsRef<[u8]>>(r: &Reassembly<B>) -> u64 {
    1 + r.key.storage() + reassembly_storage(r)
}

fn recent_storage(e: &Recent) -> u64 {
    1 + e.key.storage()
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

/// The quote an error carries (`IpSpec.ErrorAction.send`). IPv6: as much as
/// fits the minimum MTU (RFC 4443 2.4(c)). IPv4: the invoking datagram up to
/// 548 octets (576 in all), or with `Quote::Shortest` only its header and eight data
/// octets (RFC 792; RFC 1122 3.2.2), the least the spec permits.
pub(crate) fn quote_length<B: AsRef<[u8]>>(r: &Report<B>, quote: Quote) -> u64 {
    let length = r.invoking.len();
    let cap = if r.ipv6 {
        1232
    } else {
        match quote {
            Quote::Longest => 548,
            Quote::Shortest => (byte_at(r.invoking.bytes(), 0) & 15) as u64 * 4 + 8,
        }
    };
    if length < cap { length } else { cap }
}

/// The aging notices a tick queues (`IpSpec.pmtuAgeDue`): how many, and the
/// octets they are charged.
#[derive(Clone, Copy)]
pub(crate) struct Notices {
    pub(crate) notices: usize,
    pub(crate) octets: u64,
}

/// The reassemblies a tick removes, with one quote length: how many
/// reports go out, the octets they add, and the octets the removals free.
#[derive(Clone, Copy)]
pub(crate) struct DueReports {
    pub(crate) reports: usize,
    pub(crate) added: u64,
    pub(crate) freed: u64,
}

/// What a due reassembly frees and sends (`IpSpec.Machine.tick`).
#[derive(Clone, Copy)]
pub(crate) struct Expiry {
    pub(crate) due: bool,
    pub(crate) size: u64,
    pub(crate) goes: bool,
    pub(crate) octets: u64,
    pub(crate) ipv6: bool,
}

pub(crate) const NO_EXPIRY: Expiry = Expiry {
    due: false,
    size: 0,
    goes: false,
    octets: 0,
    ipv6: false,
};

/// The Time Exceeded report a due reassembly makes (`IpSpec.expiryReport`).
fn expiry_report<B: Clone>(r: &Reassembly<B>) -> Option<Report<B>> {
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
