//! The engine's state, the memory the caller gives it, its construction and
//! the small helpers every path reads.

use fictionet_codec::parse::Span;
use fictionet_core::Address;
use fictionet_core::Stream;
use fictionet_core::pool::{Packet, Packets};
use fictionet_interface_datagrams as datagrams;
use fictionet_interface_datagrams::{Leading, Options4};
use fictionet_interface_packets as packets;

use crate::addresses::Addresses;
use crate::config::{self, Config};
use crate::table::{Buckets, Chain, Ring, Row, Table, mix};

/// A datagram IP hands a transport, and takes back with a Port Unreachable
/// verdict: the packet, where the datagram lies in it, and IP's facts.
pub type Delivery<B> = datagrams::Datagram<B>;

/// An ICMP error IP hands a transport, in the packet it came in.
pub type Errored<B> = datagrams::Errored<B>;

/// What IP hands up: each item names the protocol it is for.
pub type Upward<B> = datagrams::Up<Delivery<B>, Errored<B>>;

/// What a transport or the host's ICMP part asks of IP.
pub type Request<B> = datagrams::Request<Delivery<B>, B>;

/// A SEND: the IPv4 options, then the transport's datagram, in one packet
/// (`Leading`).
pub type Send<B> = datagrams::IpSend<B, Leading>;

/// The IPv4 options a SEND carries: the first `r.options.len` octets of
/// its payload; none when the payload is shorter (`sendable4` refuses it).
pub(crate) fn options_of<B: AsRef<[u8]>>(r: &Send<B>) -> &[u8] {
    let n = r.options.len as usize;
    let payload = r.payload.as_ref();
    if n > payload.len() {
        return &[];
    }
    &payload[..n]
}

/// The transport's datagram a SEND carries: its payload after the options.
pub(crate) fn datagram_of<B: AsRef<[u8]>>(r: &Send<B>) -> &[u8] {
    let n = r.options.len as usize;
    let payload = r.payload.as_ref();
    if n > payload.len() {
        return &[];
    }
    &payload[n..]
}

/// The IPv4 options `bytes` as a header carries them, at most forty.
pub(crate) fn options4_of(bytes: &[u8]) -> Options4 {
    let mut options = Options4::NONE;
    let n = bytes.len();
    if (n == 0) | (n > 40) {
        return options;
    }
    options.octets[..n].copy_from_slice(bytes);
    options.len = n as u8;
    options
}

/// The packet of a SEND whose payload leads with `options` octets of
/// options, narrowed to the transport's datagram; as it is with none.
pub(crate) fn body_of<B: Packet>(payload: B, options: u8) -> Option<B> {
    if options == 0 {
        return Some(payload);
    }
    let length = payload.as_ref().len();
    payload.part(options as usize, length)
}

/// What IP gives the link.
pub type Downward<B> = packets::FromIp<B>;

/// What the link gives IP.
pub type Incoming<B> = packets::ToIp<B>;

/// What IP keeps of an item it owes upward until it is pulled: the shared
/// record, with a datagram or an error kept as the packet it came in and
/// where its parts lie (`Arrived`). The `Delivery` or `Errored` record is
/// built from it when the item is taken (`Ip::take_up`).
pub type Owed<B> = datagrams::Up<Arrived<B>, Arrived<B>>;

/// A received packet IP owes a transport: the packet and where its parts
/// lie. For a datagram, the IP header with its options or extension
/// headers is `..start` and the transport's octets `start..end`; for an
/// ICMP error, the ICMP message is `start..end` and its quote's upper-layer
/// header `quoted` octets into the quote. The rest is read from the packet
/// and the configuration when the record is built.
#[derive(Debug)]
pub struct Arrived<B> {
    /// The packet.
    pub packet: B,
    /// Where the IP headers end.
    pub start: u32,
    /// Where the packet's datagram ends.
    pub end: u32,
    /// For an error, where the quote's upper-layer header starts in the quote.
    pub quoted: u32,
    /// How the link received it.
    pub link: packets::LinkCast,
    /// Whether an ICMP error may be sent about it (RFC 1122 3.2.2).
    pub reportable: bool,
    /// Whether it arrived in fragments.
    pub fragmented: bool,
}

/// A range `span` of a packet the engine holds.
#[derive(Debug)]
pub struct Held<B> {
    /// The packet.
    pub buf: B,
    /// The range.
    pub span: Span,
}

impl<B: AsRef<[u8]>> Held<B> {
    /// The octets of the range, or none when it is not inside the packet.
    pub fn bytes(&self) -> &[u8] {
        let all = self.buf.as_ref();
        if self.span.start <= self.span.end {
            if self.span.end <= all.len() {
                return &all[self.span.start..self.span.end];
            }
        }
        &[]
    }

    /// How many octets the range has.
    pub fn len(&self) -> u64 {
        if self.span.start <= self.span.end {
            (self.span.end - self.span.start) as u64
        } else {
            0
        }
    }

    /// Whether the range is empty.
    pub fn is_empty(&self) -> bool {
        self.span.end <= self.span.start
    }
}

/// Reassembly keys (RFC 791 3.2; RFC 8200 4.5).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Key {
    /// Source, destination, protocol and Identification.
    V4 {
        source: u32,
        destination: u32,
        protocol: u8,
        id: u16,
    },
    /// Source, destination and Identification.
    V6 {
        source: u128,
        destination: u128,
        id: u32,
    },
}

impl Key {
    pub(crate) fn same(&self, other: &Self) -> bool {
        match (self, other) {
            (
                Self::V4 {
                    source: a,
                    destination: b,
                    protocol: c,
                    id: d,
                },
                Self::V4 {
                    source: e,
                    destination: f,
                    protocol: g,
                    id: h,
                },
            ) => (*a == *e) & (*b == *f) & (*c == *g) & (*d == *h),
            (
                Self::V6 {
                    source: a,
                    destination: b,
                    id: c,
                },
                Self::V6 {
                    source: d,
                    destination: e,
                    id: f,
                },
            ) => (*a == *d) & (*b == *e) & (*c == *f),
            (Self::V4 { .. }, Self::V6 { .. }) => false,
            (Self::V6 { .. }, Self::V4 { .. }) => false,
        }
    }

    /// The key's words for hashing.
    pub(crate) const fn words(&self) -> [u64; 4] {
        match self {
            Self::V4 {
                source,
                destination,
                protocol,
                id,
            } => [
                *source as u64,
                *destination as u64,
                ((*protocol as u64) << 16) | *id as u64,
                4,
            ],
            Self::V6 {
                source,
                destination,
                id,
            } => [
                (*source >> 64) as u64 ^ *source as u64,
                (*destination >> 64) as u64,
                *destination as u64,
                ((*id as u64) << 8) | 6,
            ],
        }
    }
}

/// The words of an address for hashing.
pub(crate) const fn address_words(a: &Address) -> (u64, u64) {
    match a {
        Address::V4(v) => (u32::from_be_bytes(*v) as u64, 4),
        Address::V6(v) => {
            let v = u128::from_be_bytes(*v);
            ((v >> 64) as u64, v as u64 ^ 6)
        }
    }
}

/// A path's MTU estimate and its discovery times (RFC 1191 6.3; RFC 8201
/// 5.3, 5.4).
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
    /// The protocol of the datagram whose report made the entry: its
    /// notices go to that protocol.
    pub protocol: u8,
    /// When the estimate's next aging notice is due, if it ages.
    pub ages_at: Option<u64>,
}

/// A route cache entry: datagrams for `destination` with `tos` go through
/// `gateway` (RFC 1122 3.3.1.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Route {
    pub destination: Address,
    pub tos: u8,
    pub gateway: Address,
}

/// One received fragment, kept as a range of its packet. `arrival` counts
/// the fragments of its reassembly that came before it.
#[derive(Debug)]
pub struct Fragment<B> {
    pub start: u32,
    pub more: bool,
    pub ecn: u8,
    pub arrival: u32,
    pub data: Held<B>,
}

/// What the offset-zero fragment brings, read from the packet of the
/// fragment row `row`: its headers end at `header_end`, the octet at
/// `field` names the protocol or header `next`, and an error about the
/// datagram quotes the packet up to `invoking_end`.
#[derive(Clone, Copy, Debug)]
pub struct Zero {
    pub row: usize,
    pub header_end: u32,
    pub field: u32,
    pub next: u8,
    pub invoking_end: u32,
    pub reportable: bool,
    pub group: bool,
}

/// One datagram in reassembly. Its fragments are the chain `fragments` in
/// the engine's fragment table, sorted by where they start.
#[derive(Clone, Copy, Debug)]
pub struct Reassembly {
    pub key: Key,
    pub hash: u64,
    pub first: u64,
    pub fragments: Chain,
    pub last: Option<u32>,
    pub zero: Option<Zero>,
    pub abandoned: bool,
}

/// One bucket of Identifications (RFC 6864 4.3; RFC 7739 5): the next value
/// its tuples get, whether it has started, the high half of its IPv6
/// Identifications, and when it last gave the last value of each of its
/// sixteen chunks of 4096 values (`ids.rs`).
#[derive(Clone, Copy, Debug)]
pub struct Ids {
    pub next: u16,
    pub high: u16,
    pub started: bool,
    pub ends: [u64; 16],
}

impl Ids {
    /// A bucket not used yet.
    pub const FRESH: Self = Self {
        next: 0,
        high: 0,
        started: false,
        ends: [crate::ids::NEVER; 16],
    };
}

/// The memory the caller gives the engine, once, when it is built. Each
/// associated type is any container of rows: an array, a boxed slice, a
/// vector made before the engine. The engine's type names no size.
pub trait Memory {
    /// The packet handle of the network's packet pool.
    type Packet: Packet;
    /// The network's packet pool.
    type Packets: Packets<Packet = Self::Packet>;
    /// What IP owes upward, oldest first.
    type Up: AsRef<[Option<Owed<Self::Packet>>]> + AsMut<[Option<Owed<Self::Packet>>]>;
    /// The link queue.
    type Down: AsRef<[Option<Downward<Self::Packet>>]> + AsMut<[Option<Downward<Self::Packet>>]>;
    /// Reassemblies.
    type Reassemblies: AsRef<[Row<Reassembly>]> + AsMut<[Row<Reassembly>]>;
    /// Fragments of every reassembly.
    type Fragments: AsRef<[Row<Fragment<Self::Packet>>]> + AsMut<[Row<Fragment<Self::Packet>>]>;
    /// The route cache.
    type Routes: AsRef<[Row<Route>]> + AsMut<[Row<Route>]>;
    /// Path MTU estimates.
    type Paths: AsRef<[Row<PathMtu>]> + AsMut<[Row<PathMtu>]>;
    /// Gateways judged failed.
    type Failed: AsRef<[Row<Address>]> + AsMut<[Row<Address>]>;
    /// Identification buckets.
    type Ids: AsRef<[Ids]> + AsMut<[Ids]>;
    /// The times IPv6 packets were sent, for Packet Too Big checks
    /// (`sent.rs`), a power of two of them.
    type Sent: AsRef<[u64]> + AsMut<[u64]>;
    /// Bucket heads of a hash index, a power of two of them.
    type Buckets: AsRef<[usize]> + AsMut<[usize]>;
}

/// The memory itself, one container of each kind.
#[derive(Debug)]
pub struct Tables<M: Memory> {
    pub packets: M::Packets,
    pub up: M::Up,
    pub down: M::Down,
    pub reassemblies: M::Reassemblies,
    pub reassembly_buckets: M::Buckets,
    pub fragments: M::Fragments,
    pub routes: M::Routes,
    pub route_buckets: M::Buckets,
    pub paths: M::Paths,
    pub path_buckets: M::Buckets,
    pub failed: M::Failed,
    pub ids: M::Ids,
    pub sent: M::Sent,
}

/// The engine: IPv4 and IPv6 between the link and the transports, over the
/// packet pool `P` and the caller's memory `M`.
pub struct Ip<M: Memory> {
    pub(crate) packets: M::Packets,
    pub(crate) config: Config,
    pub(crate) now: u64,
    pub(crate) ttl: u8,
    pub(crate) hop_limit: u8,
    /// Where each Identification bucket starts its first round.
    pub(crate) ids_stream: Stream,
    pub(crate) error_credit: u64,
    pub(crate) up: Ring<Owed<M::Packet>, M::Up>,
    pub(crate) down: Ring<crate::FromIp<M>, M::Down>,
    /// Reassemblies: IPv4 ones along `slots4`, IPv6 ones along `slots6`,
    /// each in the order they began, so the first is the first due.
    pub(crate) slots: Table<Reassembly, M::Reassemblies>,
    pub(crate) slots4: Chain,
    pub(crate) slots6: Chain,
    pub(crate) slot_index: Buckets<M::Buckets>,
    pub(crate) fragments: Table<Fragment<M::Packet>, M::Fragments>,
    /// Routes, least recently added or changed first.
    pub(crate) routes: Table<Route, M::Routes>,
    pub(crate) route_chain: Chain,
    pub(crate) route_index: Buckets<M::Buckets>,
    /// Paths that age, in the order of their next aging notice, and the
    /// paths that do not.
    pub(crate) paths: Table<PathMtu, M::Paths>,
    pub(crate) path_chain: Chain,
    pub(crate) still_chain: Chain,
    pub(crate) path_index: Buckets<M::Buckets>,
    pub(crate) failed: Table<Address, M::Failed>,
    pub(crate) failed_chain: Chain,
    pub(crate) ids: M::Ids,
    pub(crate) sent: M::Sent,
    pub(crate) addresses: Addresses,
    /// The link disabled IPv6 on the interface (RFC 4862 5.4.5): no IPv6
    /// packet is taken or sent.
    pub(crate) ipv6_disabled: bool,
    pub(crate) key: u64,
}

/// Whether the history tables of `tables` have rows, and the
/// Identification buckets and sent stamps, found by masking a hash, are a
/// power of two of them.
fn histories_hold<M: Memory>(tables: &Tables<M>) -> bool {
    let sent: &[u64] = tables.sent.as_ref();
    let routes: &[Row<Route>] = tables.routes.as_ref();
    let path_rows: &[Row<PathMtu>] = tables.paths.as_ref();
    let failed: &[Row<Address>] = tables.failed.as_ref();
    let id_rows: &[Ids] = tables.ids.as_ref();
    power_of_two(sent.len())
        & power_of_two(id_rows.len())
        & !routes.is_empty()
        & !path_rows.is_empty()
        & !failed.is_empty()
}

/// Whether `n` is a power of two (one is).
pub(crate) const fn power_of_two(n: usize) -> bool {
    if n == 0 {
        return false;
    }
    n & (n - 1) == 0
}

/// Whether `life` has passed since `at` by the clock `now`, without adding
/// to a time.
pub(crate) const fn passed(at: u64, life: u64, now: u64) -> bool {
    if at > now { false } else { now - at >= life }
}

pub(crate) const fn multicast4(a: u32) -> bool {
    a >> 28 == 14
}

pub(crate) const fn class_e4(a: u32) -> bool {
    a >> 28 == 15
}

pub(crate) const fn loopback4(a: u32) -> bool {
    a >> 24 == 127
}

pub(crate) const fn multicast6(a: u128) -> bool {
    a >> 120 == 0xff
}

/// The TOS a route or path is kept under: IPv6 paths are not told apart by
/// it (RFC 8201 5.2).
pub(crate) const fn route_tos(ipv6: bool, tos: u8) -> u8 {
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

/// RFC 1122 3.3.2 and RFC 8200 5: the largest transport message IPv6 can
/// carry within `budget` octets, with a Jumbo Payload when it passes 65535.
pub(crate) const fn max_message6(budget: u64) -> u64 {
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

/// The hash words of a path's key.
pub(crate) const fn path_words(source: &Address, destination: &Address, tos: u8) -> [u64; 4] {
    let (a, b) = address_words(source);
    let (c, d) = address_words(destination);
    [a ^ (tos as u64) << 40, b, c, d]
}

impl<M: Memory> Ip<M> {
    /// An engine for `host` at time `now`, over the packet pool `packets`
    /// and the caller's memory `tables`. None when the configuration breaks
    /// a limit of the RFCs, or a hash index's buckets are not a power of
    /// two. The first items of the link queue ask the link to deliver the
    /// configured groups and install each of the host's IPv6 addresses.
    pub fn new(host: Config, now: u64, tables: Tables<M>) -> Option<Self> {
        let history = histories_hold(&tables);
        let up = Ring::new(tables.up);
        let down = Ring::new(tables.down);
        let slots = Table::new(tables.reassemblies);
        let fragments = Table::new(tables.fragments);
        if !config::valid(
            &host,
            slots.capacity(),
            if up.capacity() < down.capacity() {
                up.capacity()
            } else {
                down.capacity()
            },
            fragments.capacity(),
            if history { 1 } else { 0 },
        ) {
            return None;
        }
        let Some(slot_index) = Buckets::new(tables.reassembly_buckets) else {
            return None;
        };
        let Some(route_index) = Buckets::new(tables.route_buckets) else {
            return None;
        };
        let Some(path_index) = Buckets::new(tables.path_buckets) else {
            return None;
        };
        let credit = host.error_burst as u64 * 1000;
        let mut ip = Self {
            packets: tables.packets,
            config: host,
            now,
            ttl: host.default_ttl,
            hop_limit: host.default_hop_limit,
            ids_stream: Stream::new(host.id_seed),
            error_credit: credit,
            up,
            down,
            slots,
            slots4: Chain::EMPTY,
            slots6: Chain::EMPTY,
            slot_index,
            fragments,
            routes: Table::new(tables.routes),
            route_chain: Chain::EMPTY,
            route_index,
            paths: Table::new(tables.paths),
            path_chain: Chain::EMPTY,
            still_chain: Chain::EMPTY,
            path_index,
            failed: Table::new(tables.failed),
            failed_chain: Chain::EMPTY,
            ids: tables.ids,
            sent: tables.sent,
            addresses: Addresses::EMPTY,
            ipv6_disabled: false,
            key: host.table_key,
        };
        ip.join_configured();
        ip.install_configured();
        Some(ip)
    }

    /// The engine's clock.
    pub const fn now(&self) -> u64 {
        self.now
    }

    /// The host's configuration.
    pub const fn config(&self) -> &Config {
        &self.config
    }

    /// Whether the upper queue holds an item.
    pub const fn holds_up(&self) -> bool {
        !self.up.is_empty()
    }

    /// Whether the link queue holds an item.
    pub const fn holds_down(&self) -> bool {
        !self.down.is_empty()
    }

    /// How many reassemblies are under way.
    pub const fn reassemblies(&self) -> usize {
        self.slots.len()
    }

    /// The oldest item IP owes upward, its record built now.
    #[inline(always)]
    pub fn take_up(&mut self) -> Option<crate::Up<M>> {
        match self.up.pop() {
            Some(owed) => Some(self.built(owed)),
            None => None,
        }
    }

    /// The oldest item of the link queue.
    #[inline(always)]
    pub fn take_down(&mut self) -> Option<crate::FromIp<M>> {
        self.down.pop()
    }

    /// Whether the oldest item of the link queue is a datagram to send.
    pub fn sends_next(&self) -> bool {
        matches!(self.down.front(), Some(packets::FromIp::Send(_)))
    }

    /// Hands an item up; dropped when the upper queue is full (the caller
    /// checked room for what an input makes).
    #[inline(always)]
    pub(crate) fn hand_up(&mut self, item: Owed<M::Packet>) {
        let _ = self.up.push(item);
    }

    /// Gives an item to the link; dropped when the link queue is full.
    #[inline(always)]
    pub(crate) fn hand_down(&mut self, item: crate::FromIp<M>) {
        let _ = self.down.push(item);
    }

    /// The hash of `words` under the engine's secret key.
    pub(crate) const fn hash(&self, words: [u64; 4]) -> u64 {
        mix(self.key, words)
    }

    /// RFC 1122 3.2.1.7: the TTL is configurable and never zero.
    pub(crate) fn set_ttl(&mut self, protocol: u8, value: u32) {
        if (value > 0) & (value <= 255) {
            self.ttl = value as u8;
        } else {
            self.hand_up(datagrams::Up::RefusedSetting { protocol, value });
        }
    }

    /// RFC 8200 3: the Hop Limit is an 8-bit field.
    pub(crate) fn set_hop_limit(&mut self, protocol: u8, value: u32) {
        if value <= 255 {
            self.hop_limit = value as u8;
        } else {
            self.hand_up(datagrams::Up::RefusedSetting { protocol, value });
        }
    }
}
