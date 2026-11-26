//! A DNS client socket matching smoltcp's `socket::dns::Socket` API.
//!
//! Built on a list of recursive servers and caller-provided query slots,
//! exposing `start_query`, `register_query_waker`, and `get_query_result`
//! between polls.
//!
//! Underneath are Fictionet's formally verified DNS protocol codec
//! (`fictionet_proto_dns`) and DNS engine (`fictionet_engine_dns`):
//! - Name validation (`Name::valid`), query framing and EDNS0 OPT encoding
//!   (`dns_message::Message::emitter`), and wire response decoding
//!   (`dns_message::ReadMessage`) run through the zero-axiom verified codec.
//! - Source port usability (RFC 5452 section 9.2), concurrent port/ID
//!   freshness, round-robin server selection, RTT-based retry timing
//!   (RFC 1035 section 7.2), work budgets, and reply matching
//!   (`Dns::reply_lookup`, RFC 5452 section 9.1 / RFC 6891) run through
//!   the verified engine.
//! - Async readiness notification (`core::task::Waker`) lives strictly
//!   here in `fictionet-net`, never in `fictionet-proto-dns` or
//!   `fictionet-engine-dns`.
//! - This module uses only `core` (no `std`, no heap allocation).

use core::fmt;
use core::ops::{Deref, Index};
#[cfg(feature = "async")]
use core::task::Waker;

use fictionet_codec::parse::Span;
use fictionet_codec::{Parse, SM, Source};
use fictionet_core::Time;
use fictionet_engine_dns::message::{Message as EngineMessage, Octets, Record as EngineRecord};
use fictionet_engine_dns::query::query_wire;
use fictionet_engine_dns::{
    Address as EngineAddress, Config as EngineConfig, Dns, EdnsMode, Endpoint as EngineEndpoint,
    Input as EngineInput, Lookup as EngineLookup, Name as EngineName, Output as EngineOutput,
    Question as EngineQuestion, Route as EngineRoute, Taken,
};
use fictionet_proto_dns::dns_message::{
    Event, Message as ProtoMessage, Name as ProtoName, ReadMessage, Record as ProtoRecord, Scratch,
    Section,
};

use crate::iface::{Context, IFACE_MAX_ADDR_COUNT, SocketHandle, SocketStorage};
use crate::socket::Socket as SetSocket;
#[cfg(feature = "async")]
use crate::socket::WakerRegistration;
use crate::storage::ManagedSlice;
use crate::wire::{DnsQueryType, IpAddress, IpEndpoint, Ipv4Address, Ipv6Address};

mod link;

pub use link::TCP_SENDS_MIN;

/// Error returned by [`Socket::set_tcp`]: the room given for query frames
/// waiting to be sent is shorter than [`TCP_SENDS_MIN`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SendsTooShort;

/// Maximum DNS wire name length in octets (RFC 1035 section 2.3.4).
pub const DNS_MAX_NAME_SIZE: usize = 255;

/// Maximum number of configured recursive DNS servers.
pub const DNS_MAX_SERVER_COUNT: usize = 4;

/// Maximum number of IP addresses returned for one completed query.
pub const DNS_MAX_RESULT_COUNT: usize = 4;

/// Standard DNS server UDP port (RFC 1035 section 4.2.1).
pub const DNS_PORT: u16 = 53;

/// Maximum concurrent lookups tracked inside the DNS engine.
const MAX_LOOKUPS: usize = 4;

/// Maximum work units / in-flight transmissions per lookup: one per
/// configured server, so every server is asked once before any is asked
/// again (RFC 1035 section 7.2).
const MAX_ATTEMPTS: usize = DNS_MAX_SERVER_COUNT;

/// Engine table size for connections and queued outputs:
/// `MAX_LOOKUPS * (2 * MAX_ATTEMPTS + 1) = 36`.
const MAX_RETAINED: usize = MAX_LOOKUPS * (2 * MAX_ATTEMPTS + 1);

/// Maximum local source addresses passed to the DNS engine.
const MAX_SOURCES: usize = IFACE_MAX_ADDR_COUNT;

/// Excluded port table capacity (unused by default, 0 excluded).
const MAX_EXCLUDED: usize = 1;

/// Maximum records accepted in a decoded UDP DNS response.
/// A 1232-octet UDP reply holds at most `(1232 - 12) / 11 = 110` records.
const MAX_RECORDS: usize = 128;

/// Maximum UDP DNS message length offered via EDNS0 (DNS Flag Day 2020 / RFC 6891).
const UDP_RECEIVE_SIZE: u16 = 1232;

/// A received reply, read in place: the engine's view of its octets.
struct Received<'p>(&'p [u8]);

impl Octets for Received<'_> {
    fn octets(&self) -> &[u8] {
        self.0
    }
}

/// A decoded reply, read in place.
type Reply<'p> = EngineMessage<Received<'p>, MAX_RECORDS>;

/// Per-server timeout budget in milliseconds (matches smoltcp's 10 s per server).
const TIMEOUT_PER_SERVER_MS: u64 = 10_000;

/// Maximum total timeout budget per query in milliseconds.
const MAX_QUERY_TIMEOUT_MS: u64 = 30_000;

/// DNS Internet class (`IN`, RFC 1035 section 3.2.4).
const CLASS_IN: u16 = 1;

/// Maximum CNAME chain hops followed inside a single reply (loop guard).
const MAX_CNAME_HOPS: usize = 16;

/// The concrete `fictionet_engine_dns::Dns` engine backing DNS sockets.
pub type DnsEngine = Dns<
    MAX_LOOKUPS,
    DNS_MAX_SERVER_COUNT,
    MAX_ATTEMPTS,
    MAX_RETAINED,
    MAX_RETAINED,
    MAX_SOURCES,
    MAX_EXCLUDED,
>;

/// Maximum queued outbound UDP DNS queries held by [`DnsRuntime`].
const MAX_DNS_TX_QUEUE: usize = 8;

/// Maximum wire length of a single outbound DNS query (12-byte header +
/// 255-byte name + 4-byte qtype/qclass + 11-byte EDNS0 OPT <= 282 bytes).
const MAX_DNS_QUERY_WIRE: usize = 512;

/// One queued outbound DNS UDP query waiting to be framed through IP/link,
/// with the engine handle of the lookup that sent it.
#[derive(Clone, Copy)]
pub(crate) struct DnsTxItem {
    pub(crate) owner: u64,
    pub(crate) local_ip: IpAddress,
    pub(crate) local_port: u16,
    pub(crate) remote_ip: IpAddress,
    pub(crate) remote_port: u16,
    pub(crate) hop_limit: Option<u8>,
    pub(crate) payload: [u8; MAX_DNS_QUERY_WIRE],
    pub(crate) len: usize,
}

impl DnsTxItem {
    const EMPTY: Self = Self {
        owner: 0,
        local_ip: IpAddress::v4(0, 0, 0, 0),
        local_port: 0,
        remote_ip: IpAddress::v4(0, 0, 0, 0),
        remote_port: 0,
        hop_limit: None,
        payload: [0; MAX_DNS_QUERY_WIRE],
        len: 0,
    };
}

/// Fixed-capacity, allocation-free ring of outbound DNS UDP queries.
pub(crate) struct DnsTxQueue {
    items: [DnsTxItem; MAX_DNS_TX_QUEUE],
    head: usize,
    len: usize,
}

impl DnsTxQueue {
    const fn new() -> Self {
        Self {
            items: [DnsTxItem::EMPTY; MAX_DNS_TX_QUEUE],
            head: 0,
            len: 0,
        }
    }

    fn push(&mut self, owner: u64, route: &DnsRoute, payload: &[u8]) -> bool {
        if self.len >= MAX_DNS_TX_QUEUE || payload.len() > MAX_DNS_QUERY_WIRE {
            return false;
        }
        let slot = (self.head + self.len) % MAX_DNS_TX_QUEUE;
        let item = &mut self.items[slot];
        item.owner = owner;
        item.local_ip = route.local_ip;
        item.local_port = route.local_port;
        item.remote_ip = route.remote_ip;
        item.remote_port = route.remote_port;
        item.hop_limit = route.hop_limit;
        item.payload[..payload.len()].copy_from_slice(payload);
        item.len = payload.len();
        self.len += 1;
        true
    }

    pub(crate) const fn front(&self) -> Option<&DnsTxItem> {
        if self.len == 0 {
            None
        } else {
            Some(&self.items[self.head])
        }
    }

    pub(crate) const fn pop(&mut self) {
        if self.len > 0 {
            self.head = (self.head + 1) % MAX_DNS_TX_QUEUE;
            self.len -= 1;
        }
    }

    /// Keeps the queries whose owner `keep` accepts, in order, and drops
    /// the others.
    fn retain(&mut self, mut keep: impl FnMut(u64) -> bool) {
        let mut kept = 0;
        let mut at = 0;
        while at < self.len {
            let from = (self.head + at) % MAX_DNS_TX_QUEUE;
            if keep(self.items[from].owner) {
                let to = (self.head + kept) % MAX_DNS_TX_QUEUE;
                if to != from {
                    self.items[to] = self.items[from];
                }
                kept += 1;
            }
            at += 1;
        }
        self.len = kept;
    }
}

/// Where one query goes: the endpoints and the sending socket's hop limit.
struct DnsRoute {
    local_ip: IpAddress,
    local_port: u16,
    remote_ip: IpAddress,
    remote_port: u16,
    hop_limit: Option<u8>,
}

/// What a received datagram was to the DNS sockets.
pub(crate) enum DnsArrival {
    /// No pending query sent from its destination port.
    Unclaimed,
    /// A pending query sent from that port, but the datagram settled no
    /// query.
    Claimed,
    /// It settled a query.
    Settled,
}

/// The one DNS engine every DNS socket in a set shares, its driver, and
/// the wire-codec scratch.
///
/// The set's sockets hold the queries; this holds the engine's lookups,
/// one per submitted query under a handle no other query of the set
/// shares, so each output and each reply reaches the query it belongs
/// to. A lookup whose query is gone (cancelled, settled, or its socket
/// removed) is cancelled in the engine and its queued sends are dropped
/// on the next poll, before anything is transmitted.
///
/// Kept out-of-line from [`Socket`] so `Socket` stays small inside
/// `SocketSet`'s enum while `dns.rs` itself remains `#![no_std]` and
/// free of heap allocation.
pub struct DnsRuntime {
    engine: Option<DnsEngine>,
    epoch_ms: u64,
    sources: [EngineEndpoint; MAX_SOURCES],
    source_count: usize,
    /// The handle the next submitted query takes.
    next_handle: u64,
    /// When the engine next needs a poll, in milliseconds.
    wake_ms: Option<u64>,
    /// The key the next DNS connection that comes up takes.
    next_key: u64,
    parser: ReadMessage,
    scratch: Scratch,
    pub(crate) tx_queue: DnsTxQueue,
}

impl DnsRuntime {
    /// Creates an idle runtime with empty codec scratch tables.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            engine: None,
            epoch_ms: 0,
            sources: [EngineEndpoint::ZERO; MAX_SOURCES],
            source_count: 0,
            next_handle: 1,
            wake_ms: None,
            next_key: 1,
            parser: ProtoMessage::parser(),
            scratch: Scratch::new(),
            tx_queue: DnsTxQueue::new(),
        }
    }

    /// When the engine next needs a poll, in milliseconds.
    pub(crate) const fn poll_at_ms(&self) -> Option<u64> {
        self.wake_ms
    }

    /// Drives the verified DNS engine (`fictionet_engine_dns::Dns`) for
    /// every DNS socket in `sockets`, for one poll: drops what queries
    /// that are gone left behind, keeps the engine's source addresses
    /// current, hands new queries to the engine, advances its clock,
    /// supplies RFC 5452 entropy draws, and gives each engine output to
    /// the query it belongs to: a UDP query is encoded into `tx_queue`
    /// with its socket's hop limit, a failure fails the query.
    ///
    /// Returns `true` if any query state changed or any datagram was
    /// queued.
    pub(crate) fn drive(
        &mut self,
        sockets: &mut [SocketStorage<'_>],
        cx: &mut Context,
        now_ms: u64,
    ) -> bool {
        let mut changed = false;
        for sock in dns_sockets(sockets) {
            sock.started = false;
            changed |= sock.fail_queries_without_servers();
        }
        self.retract_unowned(sockets);
        let pending = dns_sockets(sockets).any(|sock| sock.has_pending_queries());
        if !pending & !Self::links_busy(sockets) {
            self.wake_ms = None;
            return changed;
        }
        let (sources, unicast, source_count) = collect_sources(cx);
        if source_count == 0 {
            for sock in dns_sockets(sockets) {
                changed |= sock.fail_all_pending();
            }
            self.retract_unowned(sockets);
            self.wake_ms = None;
            return changed;
        }
        if !self.ensure_engine(sockets, sources, unicast, source_count, now_ms) {
            self.wake_ms = None;
            return changed;
        }
        if let Some(engine) = self.engine.as_mut() {
            tick_to(engine, self.epoch_ms, now_ms);
        }
        changed |= self.poll_links(sockets);
        changed |= self.submit(sockets, cx, now_ms);
        changed |= self.service(sockets, cx);
        self.wake_ms = self.next_wake(sockets, now_ms);
        changed
    }

    /// Cancels the engine lookups no pending query owns any more and drops
    /// their queued sends, so nothing more is sent for them.
    fn retract_unowned(&mut self, sockets: &mut [SocketStorage<'_>]) {
        if let Some(engine) = self.engine.as_mut() {
            let mut at = 0;
            while let Some(handle) = engine.handle_at(at) {
                if owner_of(sockets, handle).is_some() {
                    at += 1;
                } else {
                    let _ = engine.step(EngineInput::Cancel { handle });
                }
            }
        }
        self.tx_queue
            .retain(|owner| owner_of(sockets, owner).is_some());
        link::retract(sockets, |sockets, owner| owner_of(sockets, owner).is_some());
    }

    /// Builds the engine when there is none or the interface addresses
    /// changed. Every pending query then starts over in the new engine,
    /// keeping its deadline, and the old engine's queued sends are
    /// dropped. False when no engine could be built.
    #[inline(never)]
    fn ensure_engine(
        &mut self,
        sockets: &mut [SocketStorage<'_>],
        sources: [EngineEndpoint; MAX_SOURCES],
        unicast: [EngineAddress; MAX_SOURCES],
        source_count: usize,
        now_ms: u64,
    ) -> bool {
        if self.engine.is_some()
            && same_sources(&self.sources, self.source_count, &sources, source_count)
        {
            return true;
        }
        self.engine = Dns::new(build_engine_config(sources, unicast, source_count));
        self.epoch_ms = now_ms;
        self.sources = sources;
        self.source_count = source_count;
        self.tx_queue.retain(|_| false);
        Self::reset_links(sockets);
        for sock in dns_sockets(sockets) {
            sock.restart_lookups();
        }
        self.engine.is_some()
    }

    /// Moves the engine's clock to `now_ms`, gives its queued outputs to
    /// their queries (which frees the room they held), and hands it every
    /// pending query it has not seen, each under a new handle. True if a
    /// query changed or a datagram was queued.
    fn submit(&mut self, sockets: &mut [SocketStorage<'_>], cx: &mut Context, now_ms: u64) -> bool {
        let Some(engine) = self.engine.as_mut() else {
            return false;
        };
        tick_to(engine, self.epoch_ms, now_ms);
        let mut changed = drain(engine, sockets, &mut self.scratch, &mut self.tx_queue, cx);
        for sock in dns_sockets(sockets) {
            changed |= sock.submit(engine, cx, &mut self.next_handle, self.epoch_ms, now_ms);
        }
        changed
    }

    /// Drains the engine's outputs to the queries they belong to and
    /// gives it entropy draws while a lookup is due now.
    fn service(&mut self, sockets: &mut [SocketStorage<'_>], cx: &mut Context) -> bool {
        let Some(engine) = self.engine.as_mut() else {
            return false;
        };
        let mut changed = false;
        let mut steps = 0;
        while steps < MAX_LOOKUPS * 4 {
            steps += 1;
            let drained_any = engine.holds();
            changed |= drain(engine, sockets, &mut self.scratch, &mut self.tx_queue, cx);
            if !matches!(engine.wake(), Some(w) if w <= engine.now()) {
                break;
            }
            let Some((id, port)) = free_draw(sockets, cx) else {
                break;
            };
            let _ = engine.step(EngineInput::Entropy { id, port });
            let _ = engine.step(EngineInput::Tick { elapsed_ms: 0 });
            if !drained_any
                && !engine.holds()
                && !matches!(engine.wake(), Some(w) if w <= engine.now())
            {
                break;
            }
        }
        changed
    }

    /// The earliest of the engine's wake and the deadlines of the queries
    /// waiting for room in the engine; now, when such a query waits and
    /// the engine has room again.
    fn next_wake(&mut self, sockets: &mut [SocketStorage<'_>], now_ms: u64) -> Option<u64> {
        let Some(engine) = self.engine.as_mut() else {
            return None;
        };
        let room = engine.lookup_room();
        let epoch_ms = self.epoch_ms;
        let mut wake = engine.wake().map(|w| epoch_ms.saturating_add(w));
        for sock in dns_sockets(sockets) {
            if let Some(deadline) = sock.earliest_waiting_deadline() {
                let due = if room { now_ms } else { deadline };
                wake = Some(match wake {
                    Some(w) if w < due => w,
                    _ => due,
                });
            }
        }
        wake
    }

    /// Takes one UDP datagram to `local` from `remote` that no UDP socket
    /// took. It is claimed when a pending query has sent from its
    /// destination port, and goes through the reply step (`take_reply`).
    pub(crate) fn arrive(
        &mut self,
        sockets: &mut [SocketStorage<'_>],
        now_ms: u64,
        local: IpEndpoint,
        remote: IpEndpoint,
        payload: &[u8],
    ) -> DnsArrival {
        if !dns_sockets(sockets).any(|sock| sock.uses_port(local.port)) {
            return DnsArrival::Unclaimed;
        }
        let Some(engine) = self.engine.as_mut() else {
            return DnsArrival::Claimed;
        };
        tick_to(engine, self.epoch_ms, now_ms);
        // Decode with the zero-axiom verified DNS wire parser.
        let Some(msg) = decode_reply(&mut self.parser, payload, UDP_RECEIVE_SIZE as usize) else {
            return DnsArrival::Claimed;
        };
        let route = EngineRoute::Udp {
            local: engine_endpoint(local.addr, local.port),
            remote: engine_endpoint(remote.addr, remote.port),
        };
        take_reply(engine, &mut self.tx_queue, sockets, &route, &msg, payload)
    }
}

/// The reply step, for a reply on `route` (a datagram, or a frame on a DNS
/// connection) decoded as `msg` from `payload`. The verified engine matches
/// it to a lookup (`Dns::reply_lookup`: QR, OPCODE, route, ID, offered
/// size, deadline and question) and its header decides
/// (`Dns::take_reply`): over TCP after truncation, without OPT after a
/// failed extension, at another server after a server fault, or the end of
/// the lookup. NOERROR and NXDOMAIN settle the query that owns the lookup
/// from the answer section, and the lookup is then cancelled with its
/// queued sends.
fn take_reply(
    engine: &mut DnsEngine,
    tx_queue: &mut DnsTxQueue,
    sockets: &mut [SocketStorage<'_>],
    route: &EngineRoute,
    msg: &Reply<'_>,
    payload: &[u8],
) -> DnsArrival {
    let at = engine.reply_lookup(route, msg);
    let Some(handle) = engine.handle_at(at) else {
        return DnsArrival::Claimed;
    };
    let Some((socket, slot)) = owner_of(sockets, handle) else {
        return DnsArrival::Claimed;
    };
    match engine.take_reply(at, route, msg) {
        Taken::Again | Taken::Ended => return DnsArrival::Claimed,
        Taken::Answer => {}
    }
    let Some(SetSocket::Dns(sock)) = &mut sockets[socket].socket else {
        return DnsArrival::Claimed;
    };
    sock.settle(slot, msg, payload);
    let _ = engine.step(EngineInput::Cancel { handle });
    tx_queue.retain(|owner| owner != handle);
    link::retract(sockets, |_, owner| owner != handle);
    DnsArrival::Settled
}

impl Default for DnsRuntime {
    fn default() -> Self {
        Self::new()
    }
}

/// The DNS sockets among `sockets`, in slot order.
fn dns_sockets<'s, 'a>(
    sockets: &'s mut [SocketStorage<'a>],
) -> impl Iterator<Item = &'s mut Socket<'a>> {
    sockets
        .iter_mut()
        .filter_map(|slot| match &mut slot.socket {
            Some(SetSocket::Dns(sock)) => Some(sock),
            _ => None,
        })
}

/// The most draws [`free_draw`] makes before it gives up.
const DRAWS_MAX: usize = 64;

/// A query ID and a source port from the interface's DNS keystream, the
/// port one no UDP socket of the set is bound to: a reply to a port a UDP
/// socket holds goes to that socket, never to the DNS query (RFC 5452
/// section 9.2: ports "from the range of available ports"). Ports a socket
/// holds are drawn again, which keeps the free ports equally likely. None
/// when no free port came up.
fn free_draw(sockets: &[SocketStorage<'_>], cx: &mut Context) -> Option<(u16, u16)> {
    let mut tries = 0;
    while tries < DRAWS_MAX {
        tries += 1;
        let (id, port) = cx.dns_draw()?;
        if !udp_bound(sockets, port) {
            return Some((id, port));
        }
    }
    None
}

/// Whether a UDP socket of the set is bound to `port`.
fn udp_bound(sockets: &[SocketStorage<'_>], port: u16) -> bool {
    sockets.iter().any(|slot| match &slot.socket {
        Some(SetSocket::Udp(sock)) => sock.endpoint().port == port,
        _ => false,
    })
}

/// The socket slot and query slot of the pending query whose lookup has
/// engine handle `handle`.
fn owner_of(sockets: &[SocketStorage<'_>], handle: u64) -> Option<(usize, usize)> {
    let mut at = 0;
    while at < sockets.len() {
        if let Some(SetSocket::Dns(sock)) = &sockets[at].socket
            && let Some(slot) = sock.find_lookup(handle)
        {
            return Some((at, slot));
        }
        at += 1;
    }
    None
}

/// Gives every queued engine output to the query it belongs to. True if a
/// query changed or a datagram was queued.
fn drain(
    engine: &mut DnsEngine,
    sockets: &mut [SocketStorage<'_>],
    scratch: &mut Scratch,
    tx_queue: &mut DnsTxQueue,
    cx: &mut Context,
) -> bool {
    let mut changed = false;
    while let Some(out) = engine.step(EngineInput::Drain) {
        match out {
            EngineOutput::Connect { local, remote } => {
                link::connect(engine, sockets, cx, local, remote);
            }
            EngineOutput::Close { key } => link::close(sockets, key),
            EngineOutput::Query {
                handle,
                route: EngineRoute::Tcp { key },
                id,
                question,
                opt,
            } => changed |= link::send(sockets, scratch, handle, key, id, &question, opt),
            other => changed |= dispatch(sockets, scratch, tx_queue, &other),
        }
    }
    changed
}

/// Moves the engine's clock, which started at `epoch_ms`, to `now_ms`.
fn tick_to(engine: &mut DnsEngine, epoch_ms: u64, now_ms: u64) {
    let target_now = now_ms.saturating_sub(epoch_ms);
    if target_now > engine.now() {
        let elapsed = target_now - engine.now();
        let _ = engine.step(EngineInput::Tick {
            elapsed_ms: elapsed,
        });
    }
}

/// Gives one engine output to the query it belongs to: a UDP query is
/// recorded on it and encoded into `tx_queue` with its socket's hop
/// limit, a failure fails it. An output of a lookup no query owns is
/// dropped. True if a query changed or a datagram was queued.
fn dispatch(
    sockets: &mut [SocketStorage<'_>],
    scratch: &mut Scratch,
    tx_queue: &mut DnsTxQueue,
    out: &EngineOutput,
) -> bool {
    match out {
        EngineOutput::Query {
            handle,
            route: EngineRoute::Udp { local, remote },
            id,
            question,
            opt,
        } => {
            let Some((at, slot)) = owner_of(sockets, *handle) else {
                return false;
            };
            let Some(SetSocket::Dns(sock)) = &mut sockets[at].socket else {
                return false;
            };
            sock.record_attempt(slot, local.port);
            let mut wire_buf = [0u8; MAX_DNS_QUERY_WIRE];
            let Some(len) = query_wire(*id, question, *opt, scratch, &mut wire_buf) else {
                return false;
            };
            let route = DnsRoute {
                local_ip: ip_from_engine(local),
                local_port: local.port,
                remote_ip: ip_from_engine(remote),
                remote_port: remote.port,
                hop_limit: sock.hop_limit,
            };
            tx_queue.push(*handle, &route, &wire_buf[..len])
        }
        EngineOutput::Failed { handle, .. } => {
            let Some((at, slot)) = owner_of(sockets, *handle) else {
                return false;
            };
            let Some(SetSocket::Dns(sock)) = &mut sockets[at].socket else {
                return false;
            };
            sock.fail(slot)
        }
        EngineOutput::Query {
            route: EngineRoute::Tcp { .. },
            ..
        }
        | EngineOutput::Connect { .. }
        | EngineOutput::Close { .. } => false,
    }
}

/// Error returned by [`Socket::start_query`] and [`Socket::start_query_raw`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StartQueryError {
    /// Every slot in the caller's query slice is occupied.
    NoFreeSlot,
    /// The domain name is empty or has a malformed label.
    InvalidName,
    /// The wire-encoded domain name exceeds 255 octets.
    NameTooLong,
}

impl fmt::Display for StartQueryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NoFreeSlot => f.write_str("no free DNS query slot"),
            Self::InvalidName => f.write_str("invalid DNS name"),
            Self::NameTooLong => f.write_str("DNS name too long"),
        }
    }
}

impl core::error::Error for StartQueryError {}

/// Error returned by [`Socket::get_query_result`].
///
/// Use [`Socket::query_failure_reason`] before taking a result to inspect
/// the cause of a failure.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GetQueryResultError {
    /// The query has not finished yet.
    Pending,
    /// The query ended without addresses.
    Failed,
}

impl fmt::Display for GetQueryResultError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Pending => f.write_str("DNS query is still pending"),
            Self::Failed => f.write_str("DNS query failed"),
        }
    }
}

impl core::error::Error for GetQueryResultError {}

/// Reason a completed DNS query ended without addresses.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QueryFailureReason {
    /// No usable answer arrived, for example because of a timeout or CNAME loop.
    NoAnswer,
    /// The name does not exist (NXDOMAIN, RFC 1034 section 5.2.1).
    NoSuchName,
    /// The response contained no addresses of the requested type.
    NoData,
}

/// Fixed-capacity, allocation-free list of IP addresses returned by a
/// completed DNS query, matching smoltcp's `heapless::Vec` result ergonomics.
#[derive(Clone, Copy, Eq)]
pub struct QueryResult {
    items: [IpAddress; DNS_MAX_RESULT_COUNT],
    len: usize,
}

impl QueryResult {
    /// Creates an empty result list.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            items: [IpAddress::v4(0, 0, 0, 0); DNS_MAX_RESULT_COUNT],
            len: 0,
        }
    }

    /// Appends `addr` if capacity remains; returns `Err(addr)` when full.
    ///
    /// # Errors
    ///
    /// Returns `addr` when [`DNS_MAX_RESULT_COUNT`] addresses are already stored.
    pub const fn push(&mut self, addr: IpAddress) -> Result<(), IpAddress> {
        if self.len >= DNS_MAX_RESULT_COUNT {
            return Err(addr);
        }
        self.items[self.len] = addr;
        self.len += 1;
        Ok(())
    }

    /// Number of addresses in the result.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Whether the result contains no addresses.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Slice of stored addresses.
    #[must_use]
    pub fn as_slice(&self) -> &[IpAddress] {
        &self.items[..self.len]
    }

    /// Iterator over the stored addresses.
    pub fn iter(&self) -> core::slice::Iter<'_, IpAddress> {
        self.as_slice().iter()
    }
}

impl Default for QueryResult {
    fn default() -> Self {
        Self::new()
    }
}

impl Deref for QueryResult {
    type Target = [IpAddress];
    fn deref(&self) -> &[IpAddress] {
        self.as_slice()
    }
}

impl AsRef<[IpAddress]> for QueryResult {
    fn as_ref(&self) -> &[IpAddress] {
        self.as_slice()
    }
}

impl Index<usize> for QueryResult {
    type Output = IpAddress;
    fn index(&self, index: usize) -> &Self::Output {
        &self.as_slice()[index]
    }
}

impl PartialEq for QueryResult {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl PartialEq<[IpAddress]> for QueryResult {
    fn eq(&self, other: &[IpAddress]) -> bool {
        self.as_slice() == other
    }
}

impl<const N: usize> PartialEq<[IpAddress; N]> for QueryResult {
    fn eq(&self, other: &[IpAddress; N]) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl fmt::Debug for QueryResult {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.as_slice()).finish()
    }
}

impl<'a> IntoIterator for &'a QueryResult {
    type Item = &'a IpAddress;
    type IntoIter = core::slice::Iter<'a, IpAddress>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// Iterator consuming a [`QueryResult`] without allocation.
#[derive(Debug, Clone)]
pub struct QueryResultIntoIter {
    result: QueryResult,
    at: usize,
}

impl Iterator for QueryResultIntoIter {
    type Item = IpAddress;
    fn next(&mut self) -> Option<Self::Item> {
        if self.at >= self.result.len {
            return None;
        }
        let item = self.result.items[self.at];
        self.at += 1;
        Some(item)
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        let left = self.result.len.saturating_sub(self.at);
        (left, Some(left))
    }
}

impl ExactSizeIterator for QueryResultIntoIter {}

impl IntoIterator for QueryResult {
    type Item = IpAddress;
    type IntoIter = QueryResultIntoIter;
    fn into_iter(self) -> Self::IntoIter {
        QueryResultIntoIter {
            result: self,
            at: 0,
        }
    }
}

/// A handle to an in-progress DNS query inside a [`Socket`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct QueryHandle(usize);

/// State for one DNS query slot.
///
/// Public only so callers can allocate query slot arrays externally
/// (for example `[const { None }; 4]`) and pass them to [`Socket::new`].
#[derive(Debug)]
pub struct DnsQuery {
    state: QueryState,
    #[cfg(feature = "async")]
    waker: WakerRegistration,
}

impl DnsQuery {
    #[allow(
        clippy::missing_const_for_fn,
        reason = "wakes WakerRegistration when the async feature is enabled"
    )]
    fn set_state(&mut self, state: QueryState) {
        self.state = state;
        #[cfg(feature = "async")]
        self.waker.wake();
    }
}

#[derive(Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "fixed no_std query slot storage without heap allocation"
)]
enum QueryState {
    Pending(PendingQuery),
    Completed(QueryResult),
    Failure(QueryFailureReason),
}

#[derive(Clone, Copy)]
struct PendingQuery {
    /// The handle of its engine lookup, once the engine has taken it.
    engine_handle: Option<u64>,
    name: EngineName,
    qtype: DnsQueryType,
    /// How long the query may take, from the first poll that sees it.
    budget_ms: u64,
    /// When it fails: set by the first poll that sees it, from that poll's
    /// time, so a query started while the stack was idle has its whole
    /// budget.
    deadline_ms: Option<u64>,
    servers: [EngineEndpoint; DNS_MAX_SERVER_COUNT],
    server_count: usize,
    ports: [u16; MAX_ATTEMPTS],
    sent_count: usize,
}

impl fmt::Debug for PendingQuery {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PendingQuery")
            .field("engine_handle", &self.engine_handle)
            .field("qtype", &self.qtype)
            .field("deadline_ms", &self.deadline_ms)
            .field("sent_count", &self.sent_count)
            .finish_non_exhaustive()
    }
}

impl PendingQuery {
    /// Starts the query's clock at `now_ms` unless it runs already.
    const fn start_clock(&mut self, now_ms: u64) {
        if self.deadline_ms.is_none() {
            self.deadline_ms = Some(now_ms.saturating_add(self.budget_ms));
        }
    }

    /// When the query fails; never before its clock starts.
    const fn deadline(&self) -> u64 {
        match self.deadline_ms {
            Some(at) => at,
            None => u64::MAX,
        }
    }

    const fn record_attempt(&mut self, port: u16) {
        if self.sent_count < MAX_ATTEMPTS {
            self.ports[self.sent_count] = port;
            self.sent_count += 1;
        } else {
            // Overwrite oldest attempt if more than MAX_ATTEMPTS were recorded.
            let mut i = 1;
            while i < MAX_ATTEMPTS {
                self.ports[i - 1] = self.ports[i];
                i += 1;
            }
            self.ports[MAX_ATTEMPTS - 1] = port;
        }
    }

    const fn uses_port(&self, port: u16) -> bool {
        let mut i = 0;
        while i < self.sent_count {
            if self.ports[i] == port {
                return true;
            }
            i += 1;
        }
        false
    }
}

/// A Domain Name System client socket wrapping [`fictionet_engine_dns::Dns`]
/// and [`fictionet_proto_dns`].
pub struct Socket<'a> {
    servers: [IpAddress; DNS_MAX_SERVER_COUNT],
    server_count: usize,
    queries: ManagedSlice<'a, Option<DnsQuery>>,
    hop_limit: Option<u8>,
    /// A query started since the last poll: the next poll hands it to the
    /// engine.
    started: bool,
    /// The TCP connection the socket's lookups may ask over (RFC 7766).
    tcp: Option<link::Tcp<'a>>,
}

impl fmt::Debug for Socket<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Socket")
            .field("servers", &&self.servers[..self.server_count])
            .field("query_slots", &self.queries.len())
            .field("hop_limit", &self.hop_limit)
            .finish_non_exhaustive()
    }
}

impl<'a> Socket<'a> {
    /// Creates a DNS socket configured with `servers` and backed by `queries`.
    ///
    /// Truncates `servers` if more than [`DNS_MAX_SERVER_COUNT`] are provided,
    /// matching smoltcp's behavior.
    pub fn new<Q>(servers: &[IpAddress], queries: Q) -> Self
    where
        Q: Into<ManagedSlice<'a, Option<DnsQuery>>>,
    {
        let mut sock = Self {
            servers: [IpAddress::v4(0, 0, 0, 0); DNS_MAX_SERVER_COUNT],
            server_count: 0,
            queries: queries.into(),
            hop_limit: None,
            started: false,
            tcp: None,
        };
        sock.update_servers(servers);
        sock
    }

    /// Gives the socket the TCP socket `handle` of the same set, with
    /// `frames` to receive replies into, for queries over TCP: after a
    /// truncated UDP reply a lookup asks again over TCP (RFC 2181 section
    /// 9, RFC 7766 section 5: stub resolvers "MUST support TCP"). The TCP
    /// socket must be closed when the resolver opens it and is left to it
    /// while the resolver uses it. A reply longer than `frames` (two octets
    /// of length and the message, at most 65,537 octets) cannot be read,
    /// and its connection is closed. Without it, a truncated reply ends
    /// the lookup.
    ///
    /// `sends` holds the query frames waiting for room in the TCP socket's
    /// send buffer: a query goes out whole and once however small that
    /// buffer is, written as the server acknowledges what is ahead of it.
    ///
    /// # Errors
    ///
    /// [`SendsTooShort`] when `sends` is shorter than [`TCP_SENDS_MIN`];
    /// the socket then has no TCP connection.
    pub fn set_tcp<F, G>(
        &mut self,
        handle: SocketHandle,
        frames: F,
        sends: G,
    ) -> Result<(), SendsTooShort>
    where
        F: Into<ManagedSlice<'a, u8>>,
        G: Into<ManagedSlice<'a, u8>>,
    {
        let sends = sends.into();
        if sends.len() < TCP_SENDS_MIN {
            self.tcp = None;
            return Err(SendsTooShort);
        }
        self.tcp = Some(link::Tcp {
            handle,
            frames: frames.into(),
            held: 0,
            sends: link::Sends::new(sends),
            link: link::Link::Free,
        });
        Ok(())
    }

    /// Replaces the list of recursive DNS servers.
    ///
    /// Truncates `servers` if more than [`DNS_MAX_SERVER_COUNT`] are provided.
    pub const fn update_servers(&mut self, servers: &[IpAddress]) {
        let count = if servers.len() > DNS_MAX_SERVER_COUNT {
            DNS_MAX_SERVER_COUNT
        } else {
            servers.len()
        };
        let mut i = 0;
        while i < count {
            self.servers[i] = servers[i];
            i += 1;
        }
        self.server_count = count;
    }

    /// Returns the configured DNS servers.
    #[must_use]
    pub fn servers(&self) -> &[IpAddress] {
        &self.servers[..self.server_count]
    }

    /// Returns the IPv4 TTL / IPv6 hop limit set for outgoing DNS queries.
    #[must_use]
    pub const fn hop_limit(&self) -> Option<u8> {
        self.hop_limit
    }

    /// Sets the IPv4 TTL / IPv6 hop limit for outgoing DNS queries.
    ///
    /// # Panics
    ///
    /// Panics if `hop_limit` is `Some(0)` (RFC 1122 section 3.2.1.7).
    pub const fn set_hop_limit(&mut self, hop_limit: Option<u8>) {
        if let Some(0) = hop_limit {
            panic!("the time-to-live value of a packet must not be zero");
        }
        self.hop_limit = hop_limit;
    }

    /// Starts a DNS query for human-readable `name` (such as `"example.com"`
    /// or `"example.com."`) of record type `query_type`.
    ///
    /// # Errors
    ///
    /// - [`StartQueryError::InvalidName`] for an empty name, empty label, or
    ///   label exceeding 63 octets.
    /// - [`StartQueryError::NameTooLong`] when the wire form exceeds 255 octets.
    /// - [`StartQueryError::NoFreeSlot`] when all query slots are occupied.
    pub fn start_query(
        &mut self,
        cx: &mut Context,
        name: &str,
        query_type: DnsQueryType,
    ) -> Result<QueryHandle, StartQueryError> {
        let mut wire = [0u8; DNS_MAX_NAME_SIZE];
        let wire_len = encode_human_name(name, &mut wire)?;
        self.start_query_raw(cx, &wire[..wire_len], query_type)
    }

    /// Starts a DNS query using an uncompressed wire-format domain name
    /// (for example `b"\x07example\x03com\x00"`).
    ///
    /// # Errors
    ///
    /// - [`StartQueryError::NameTooLong`] if `raw_name.len() > 255`.
    /// - [`StartQueryError::InvalidName`] if `raw_name` fails verified
    ///   `fictionet_engine_dns::Name::valid()`.
    /// - [`StartQueryError::NoFreeSlot`] when all query slots are occupied.
    pub fn start_query_raw(
        &mut self,
        _cx: &mut Context,
        raw_name: &[u8],
        query_type: DnsQueryType,
    ) -> Result<QueryHandle, StartQueryError> {
        if raw_name.len() > DNS_MAX_NAME_SIZE {
            return Err(StartQueryError::NameTooLong);
        }
        let Some(name) = EngineName::from_wire(raw_name) else {
            return Err(StartQueryError::NameTooLong);
        };
        if !name.valid() {
            return Err(StartQueryError::InvalidName);
        }

        let Some(slot_idx) = self.find_free_slot() else {
            return Err(StartQueryError::NoFreeSlot);
        };

        let (servers, server_count) = self.query_servers();
        let budget = if server_count == 0 {
            TIMEOUT_PER_SERVER_MS
        } else {
            let total = (server_count as u64).saturating_mul(TIMEOUT_PER_SERVER_MS);
            if total > MAX_QUERY_TIMEOUT_MS {
                MAX_QUERY_TIMEOUT_MS
            } else {
                total
            }
        };

        self.queries[slot_idx] = Some(DnsQuery {
            state: QueryState::Pending(PendingQuery {
                engine_handle: None,
                name,
                qtype: query_type,
                budget_ms: budget,
                deadline_ms: None,
                servers,
                server_count,
                ports: [0; MAX_ATTEMPTS],
                sent_count: 0,
            }),
            #[cfg(feature = "async")]
            waker: WakerRegistration::new(),
        });
        self.started = true;
        Ok(QueryHandle(slot_idx))
    }

    /// Retrieves the result of a query.
    ///
    /// Frees the query slot once the query has completed or failed.
    ///
    /// # Errors
    ///
    /// - [`GetQueryResultError::Pending`] if the query is still in progress.
    /// - [`GetQueryResultError::Failed`] if the query failed.
    ///
    /// # Panics
    ///
    /// Panics if `handle` refers to a free or out-of-bounds query slot.
    pub fn get_query_result(
        &mut self,
        handle: QueryHandle,
    ) -> Result<QueryResult, GetQueryResultError> {
        let slot = &mut self.queries[handle.0];
        let query = slot
            .as_ref()
            .expect("DNS query handle refers to a free slot");
        match query.state {
            QueryState::Pending(_) => Err(GetQueryResultError::Pending),
            QueryState::Completed(result) => {
                *slot = None;
                Ok(result)
            }
            QueryState::Failure(_) => {
                *slot = None;
                Err(GetQueryResultError::Failed)
            }
        }
    }

    /// Reads the failure reason without freeing the slot. Returns `None`
    /// while the query is pending or after it succeeds.
    ///
    /// # Panics
    ///
    /// Panics if `handle` refers to a free or out-of-bounds query slot.
    #[must_use]
    pub fn query_failure_reason(&self, handle: QueryHandle) -> Option<QueryFailureReason> {
        match self.queries[handle.0]
            .as_ref()
            .expect("DNS query handle refers to a free slot")
            .state
        {
            QueryState::Failure(reason) => Some(reason),
            QueryState::Pending(_) | QueryState::Completed(_) => None,
        }
    }

    /// Cancels an in-progress or finished query and frees its slot.
    ///
    /// Nothing more is sent for a cancelled query: the next poll takes
    /// back its queued, not yet transmitted, query before it transmits
    /// anything, and stops its retransmissions.
    ///
    /// # Panics
    ///
    /// Panics if `handle` refers to an already free or out-of-bounds slot.
    pub fn cancel_query(&mut self, handle: QueryHandle) {
        let slot = &mut self.queries[handle.0];
        assert!(slot.is_some(), "canceling DNS query in a free slot");
        *slot = None;
    }

    /// Registers a [`Waker`] to be notified when the query finishes
    /// (completes or fails).
    ///
    /// # Panics
    ///
    /// Panics if `handle` refers to a free or out-of-bounds slot.
    #[cfg(feature = "async")]
    pub fn register_query_waker(&mut self, handle: QueryHandle, waker: &Waker) {
        let query = self.queries[handle.0]
            .as_mut()
            .expect("DNS query handle refers to a free slot");
        query.waker.register(waker);
    }

    /// Earliest poll time in milliseconds needed by this socket itself:
    /// now, when a query started since the last poll. The engine's own
    /// wake is [`DnsRuntime::poll_at_ms`].
    #[must_use]
    pub(crate) const fn poll_at_ms(&self) -> Option<u64> {
        if self.started { Some(0) } else { None }
    }

    /// Whether any pending query is listening on local UDP `port`.
    #[must_use]
    pub(crate) fn uses_port(&self, port: u16) -> bool {
        if port == 0 {
            return false;
        }
        let mut i = 0;
        while i < self.queries.len() {
            if let Some(DnsQuery {
                state: QueryState::Pending(pq),
                ..
            }) = &self.queries[i]
                && pq.uses_port(port)
            {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Detaches every pending query from its engine lookup: each starts
    /// over, keeping its deadline, when it is next handed to an engine.
    /// Used when the engine is rebuilt.
    fn restart_lookups(&mut self) {
        let mut i = 0;
        while i < self.queries.len() {
            if let Some(DnsQuery {
                state: QueryState::Pending(pq),
                ..
            }) = &mut self.queries[i]
            {
                pq.engine_handle = None;
                pq.sent_count = 0;
            }
            i += 1;
        }
    }

    /// Detaches the socket from the set it leaves: its pending queries
    /// start over in the next set that polls it.
    pub(crate) fn leave_set(&mut self) {
        self.restart_lookups();
        self.started = self.has_pending_queries();
    }

    /// The configured servers a query asks, each once and in order: the
    /// unspecified address and a repeat of an earlier server are left out.
    fn query_servers(&self) -> ([EngineEndpoint; DNS_MAX_SERVER_COUNT], usize) {
        let mut servers = [EngineEndpoint::ZERO; DNS_MAX_SERVER_COUNT];
        let mut count = 0;
        let mut i = 0;
        while i < self.server_count {
            let addr = self.servers[i];
            let server = engine_endpoint(addr, DNS_PORT);
            let repeated = servers[..count].iter().any(|s| s.same(&server));
            if !addr.is_unspecified() && !repeated {
                servers[count] = server;
                count += 1;
            }
            i += 1;
        }
        (servers, count)
    }

    fn find_free_slot(&self) -> Option<usize> {
        let mut i = 0;
        while i < self.queries.len() {
            if self.queries[i].is_none() {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    fn has_pending_queries(&self) -> bool {
        let mut i = 0;
        while i < self.queries.len() {
            if matches!(
                self.queries[i],
                Some(DnsQuery {
                    state: QueryState::Pending(_),
                    ..
                })
            ) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// The query slot of the pending query whose lookup has engine handle
    /// `handle`.
    fn find_lookup(&self, handle: u64) -> Option<usize> {
        let mut i = 0;
        while i < self.queries.len() {
            if let Some(DnsQuery {
                state: QueryState::Pending(pq),
                ..
            }) = &self.queries[i]
                && pq.engine_handle == Some(handle)
            {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    /// Hands each pending query the engine has not seen to `engine`, under
    /// the handle `next_handle` names, which then moves on. A query the
    /// engine has no room for waits for a later poll, and fails once its
    /// deadline has passed. True if a query failed.
    fn submit(
        &mut self,
        engine: &mut DnsEngine,
        cx: &Context,
        next_handle: &mut u64,
        epoch_ms: u64,
        now_ms: u64,
    ) -> bool {
        let mut changed = false;
        let mut i = 0;
        while i < self.queries.len() {
            if let Some(DnsQuery {
                state: QueryState::Pending(pq),
                ..
            }) = &mut self.queries[i]
            {
                pq.start_clock(now_ms);
            }
            let to_submit = match &self.queries[i] {
                Some(DnsQuery {
                    state: QueryState::Pending(pq),
                    ..
                }) if pq.engine_handle.is_none() => Some(*pq),
                _ => None,
            };
            if let Some(pq) = to_submit {
                let handle = *next_handle;
                let lookup = EngineLookup {
                    handle,
                    question: EngineQuestion {
                        name: pq.name,
                        qtype: pq.qtype.to_u16(),
                        qclass: CLASS_IN,
                    },
                    servers: pq.servers,
                    server_count: pq.server_count,
                    sources: chosen_sources(cx, &pq.servers, pq.server_count),
                    deadline: pq.deadline().saturating_sub(epoch_ms),
                    tcp_first: false,
                    edns: EdnsMode::Optional,
                };
                // The engine answers at once only when it has no room
                // (`Failure::Busy`); otherwise the lookup is its own.
                if engine.step(EngineInput::Lookup(lookup)).is_none() {
                    *next_handle = handle.wrapping_add(1).max(1);
                    if let Some(DnsQuery {
                        state: QueryState::Pending(slot_pq),
                        ..
                    }) = &mut self.queries[i]
                    {
                        slot_pq.engine_handle = Some(handle);
                    }
                } else if pq.deadline() <= now_ms {
                    changed |= self.fail(i);
                }
            }
            i += 1;
        }
        changed
    }

    /// The earliest deadline of the pending queries the engine has not
    /// taken.
    fn earliest_waiting_deadline(&self) -> Option<u64> {
        let mut earliest: Option<u64> = None;
        let mut i = 0;
        while i < self.queries.len() {
            if let Some(DnsQuery {
                state: QueryState::Pending(pq),
                ..
            }) = &self.queries[i]
                && pq.engine_handle.is_none()
                && earliest.is_none_or(|e| pq.deadline() < e)
            {
                earliest = Some(pq.deadline());
            }
            i += 1;
        }
        earliest
    }

    /// Records a send of the pending query in slot `slot` from local port
    /// `port`, so a reply to that port reaches the DNS sockets.
    fn record_attempt(&mut self, slot: usize, port: u16) {
        if let Some(DnsQuery {
            state: QueryState::Pending(pq),
            ..
        }) = &mut self.queries[slot]
        {
            pq.record_attempt(port);
        }
    }

    /// Fails the pending query in slot `slot`. True if it was pending.
    fn fail(&mut self, slot: usize) -> bool {
        self.fail_with(slot, QueryFailureReason::NoAnswer)
    }

    /// Ends the pending query in slot `slot` with `why`. True if it was
    /// pending.
    fn fail_with(&mut self, slot: usize, why: QueryFailureReason) -> bool {
        let pending = matches!(
            self.queries[slot],
            Some(DnsQuery {
                state: QueryState::Pending(_),
                ..
            })
        );
        if pending && let Some(q) = self.queries[slot].as_mut() {
            q.set_state(QueryState::Failure(why));
        }
        pending
    }

    /// Settles the pending query in slot `slot` with the reply `msg`,
    /// which the engine matched to its lookup. True if the query left
    /// the pending state.
    fn settle(&mut self, slot: usize, msg: &Reply<'_>, payload: &[u8]) -> bool {
        // The engine's reply step left only NOERROR and NXDOMAIN; NXDOMAIN
        // is authoritative non-existence.
        if msg.full_rcode() == 3 {
            return self.fail_with(slot, QueryFailureReason::NoSuchName);
        }
        let (start_name, qtype) = match &self.queries[slot] {
            Some(DnsQuery {
                state: QueryState::Pending(pq),
                ..
            }) => (pq.name, pq.qtype),
            _ => return false,
        };
        let new_state = match extract_addresses(msg, payload, start_name, qtype) {
            None => QueryState::Failure(QueryFailureReason::NoAnswer),
            Some(addresses) if addresses.is_empty() => {
                QueryState::Failure(QueryFailureReason::NoData)
            }
            Some(addresses) => QueryState::Completed(addresses),
        };
        if let Some(q) = self.queries[slot].as_mut() {
            q.set_state(new_state);
        }
        true
    }

    fn fail_queries_without_servers(&mut self) -> bool {
        let mut changed = false;
        let mut idx = 0;
        while idx < self.queries.len() {
            let no_servers = matches!(
                self.queries[idx],
                Some(DnsQuery {
                    state: QueryState::Pending(pq),
                    ..
                }) if pq.server_count == 0
            );
            if no_servers {
                changed |= self.fail(idx);
            }
            idx += 1;
        }
        changed
    }

    fn fail_all_pending(&mut self) -> bool {
        let mut changed = false;
        let mut i = 0;
        while i < self.queries.len() {
            changed |= self.fail(i);
            i += 1;
        }
        changed
    }
}

/// Zero-allocation byte [`Source`] feeding a `&[u8]` slice to `ReadMessage`.
struct SliceSource<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> SliceSource<'a> {
    const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, at: 0 }
    }
}

impl Source<u8> for SliceSource<'_> {
    fn next(&mut self) -> Option<u8> {
        let b = *self.bytes.get(self.at)?;
        self.at += 1;
        Some(b)
    }

    fn ready(&self) -> &[u8] {
        self.bytes.get(self.at..).unwrap_or(&[])
    }

    fn skip(&mut self, n: usize) {
        self.at = self.at.saturating_add(n).min(self.bytes.len());
    }
}

/// Decodes a wire DNS message with `fictionet_proto_dns::dns_message::ReadMessage`
/// into an `EngineMessage` for verified reply matching.
fn decode_reply<'p>(
    parser: &mut ReadMessage,
    payload: &'p [u8],
    size_max: usize,
) -> Option<Reply<'p>> {
    if payload.len() < 12 || payload.len() > size_max {
        return None;
    }
    let octets = Received(payload);
    parser.reset();
    let mut input = SliceSource::new(payload);
    let mut msg = EngineMessage {
        octets,
        question_at: 12,
        question_end: 12,
        records: [EngineRecord::ZERO; MAX_RECORDS],
        answers: 0,
        authorities: 0,
        additionals: 0,
    };
    let mut rec_count = 0usize;
    let mut saw_header = false;
    let mut saw_question = false;

    loop {
        parser.step(Time(0), &mut input);
        let Some(event_res) = parser.next() else {
            parser.end().ok()?;
            break;
        };
        let fed = event_res.ok()?;
        let is_last = fed.is_last();
        match fed.found() {
            Event::Header(_) => saw_header = true,
            Event::Question(q) => {
                if !saw_question {
                    msg.question_at = q.name.wire.start as u16;
                    saw_question = true;
                }
                msg.question_end = q.name.wire.end.saturating_add(4) as u16;
            }
            Event::Record(section, r) => {
                push_decoded_record(&mut msg, &mut rec_count, section, r)?;
            }
        }
        if is_last {
            if input.at != payload.len() {
                return None;
            }
            break;
        }
    }

    saw_header.then_some(msg)
}

const fn push_decoded_record(
    msg: &mut Reply<'_>,
    rec_count: &mut usize,
    section: Section,
    r: ProtoRecord,
) -> Option<()> {
    if *rec_count >= MAX_RECORDS {
        return None;
    }
    msg.records[*rec_count] = EngineRecord {
        name_at: r.name.wire.start as u16,
        kind: r.kind,
        class: r.class,
        ttl: r.ttl,
        data_start: r.data.start as u16,
        data_end: r.data.end as u16,
    };
    *rec_count += 1;
    match section {
        Section::Answer => msg.answers = msg.answers.saturating_add(1),
        Section::Authority => msg.authorities = msg.authorities.saturating_add(1),
        Section::Additional => msg.additionals = msg.additionals.saturating_add(1),
    }
    Some(())
}

/// Extracts matching A / AAAA addresses from a verified decoded reply,
/// following in-packet CNAME aliases up to [`MAX_CNAME_HOPS`]. None when
/// the chain needs one more alias than that, as every loop does (RFC 1034
/// section 3.6.2: "CNAME chains should be followed and CNAME loops
/// signalled as an error").
fn extract_addresses(
    msg: &Reply<'_>,
    payload: &[u8],
    start_name: EngineName,
    qtype: DnsQueryType,
) -> Option<QueryResult> {
    let mut target = start_name;
    let mut result = QueryResult::new();
    let answer_count = (msg.answers as usize).min(MAX_RECORDS);

    // First resolve any in-packet CNAME chain cleanly (even if out of order):
    // the chain ends at a name with no alias; a name with an alias after
    // MAX_CNAME_HOPS of them (a longer chain, or a loop) gives no result.
    let mut hops = 0;
    loop {
        let mut alias = None;
        let mut i = 0;
        while i < answer_count {
            let rec = msg.records[i];
            if rec.class == CLASS_IN
                && rec.kind == DnsQueryType::Cname.to_u16()
                && msg.name_is(rec.name_at as usize, &target)
                && let Some(next_name) =
                    expand_wire_name(payload, rec.data_start as usize, rec.data_end as usize)
            {
                alias = Some(next_name);
                break;
            }
            i += 1;
        }
        let Some(next_name) = alias else {
            break;
        };
        if hops == MAX_CNAME_HOPS {
            return None;
        }
        target = next_name;
        hops += 1;
    }

    // Collect matching A or AAAA records for the resolved target name.
    let mut i = 0;
    while i < answer_count {
        let rec = msg.records[i];
        if rec.class == CLASS_IN && msg.name_is(rec.name_at as usize, &target) {
            let start = rec.data_start as usize;
            let end = rec.data_end as usize;
            if let Some(rdata) = payload.get(start..end) {
                match (qtype, rec.kind, rdata.len()) {
                    (DnsQueryType::A, 1, 4) => {
                        let addr = Ipv4Address::new(rdata[0], rdata[1], rdata[2], rdata[3]);
                        let _ = result.push(IpAddress::Ipv4(addr));
                    }
                    (DnsQueryType::Aaaa, 28, 16) => {
                        let mut octets = [0u8; 16];
                        octets.copy_from_slice(rdata);
                        let _ = result.push(IpAddress::Ipv6(Ipv6Address::from(octets)));
                    }
                    _ => {}
                }
            }
        }
        i += 1;
    }

    Some(result)
}

/// Expands a (possibly compressed) wire name inside `payload[start..end]`
/// into an uncompressed `EngineName` using `fictionet_proto_dns::dns_message::Name::labels`.
fn expand_wire_name(payload: &[u8], start: usize, end: usize) -> Option<EngineName> {
    let proto_name = ProtoName {
        wire: Span { start, end },
    };
    let labels = proto_name.labels(payload).ok()?;
    let mut wire = [0u8; DNS_MAX_NAME_SIZE];
    let mut len = 0usize;
    for label in labels {
        if label.is_empty() || label.len() > 63 {
            return None;
        }
        if len + 1 + label.len() + 1 > DNS_MAX_NAME_SIZE {
            return None;
        }
        wire[len] = label.len() as u8;
        len += 1;
        wire[len..len + label.len()].copy_from_slice(label);
        len += label.len();
    }
    if len >= DNS_MAX_NAME_SIZE {
        return None;
    }
    wire[len] = 0;
    len += 1;
    let name = EngineName::from_wire(&wire[..len])?;
    if name.valid() { Some(name) } else { None }
}

/// Converts a human-readable host name (`"example.com"` or `"example.com."`)
/// into uncompressed DNS wire format inside `out`.
fn encode_human_name(
    name: &str,
    out: &mut [u8; DNS_MAX_NAME_SIZE],
) -> Result<usize, StartQueryError> {
    let mut bytes = name.as_bytes();
    if bytes.is_empty() {
        return Err(StartQueryError::InvalidName);
    }
    if bytes[bytes.len() - 1] == b'.' {
        bytes = &bytes[..bytes.len() - 1];
        if bytes.is_empty() {
            return Err(StartQueryError::InvalidName);
        }
    }

    let mut pos = 0usize;
    for label in bytes.split(|&b| b == b'.') {
        if label.is_empty() || label.len() > 63 {
            return Err(StartQueryError::InvalidName);
        }
        if pos + 1 + label.len() + 1 > DNS_MAX_NAME_SIZE {
            return Err(StartQueryError::NameTooLong);
        }
        out[pos] = label.len() as u8;
        pos += 1;
        out[pos..pos + label.len()].copy_from_slice(label);
        pos += label.len();
    }
    if pos >= DNS_MAX_NAME_SIZE {
        return Err(StartQueryError::NameTooLong);
    }
    out[pos] = 0;
    pos += 1;
    Ok(pos)
}

pub(crate) const fn engine_endpoint(addr: IpAddress, port: u16) -> EngineEndpoint {
    match addr {
        IpAddress::Ipv4(v4) => {
            let o = v4.octets();
            EngineEndpoint {
                addr: [o[0], o[1], o[2], o[3], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
                wide: false,
                port,
            }
        }
        IpAddress::Ipv6(v6) => EngineEndpoint {
            addr: v6.octets(),
            wide: true,
            port,
        },
    }
}

pub(crate) const fn engine_address(addr: IpAddress) -> EngineAddress {
    match addr {
        IpAddress::Ipv4(v4) => {
            let o = v4.octets();
            EngineAddress {
                addr: [o[0], o[1], o[2], o[3], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
                wide: false,
            }
        }
        IpAddress::Ipv6(v6) => EngineAddress {
            addr: v6.octets(),
            wide: true,
        },
    }
}

pub(crate) const fn ip_from_engine(ep: &EngineEndpoint) -> IpAddress {
    if ep.wide {
        IpAddress::Ipv6(Ipv6Address::from_octets(ep.addr))
    } else {
        IpAddress::Ipv4(Ipv4Address::new(
            ep.addr[0], ep.addr[1], ep.addr[2], ep.addr[3],
        ))
    }
}

/// For each of the first `count` servers, the address the interface sends
/// to it from (`Context::get_source_address`: RFC 6724 section 5 for IPv6,
/// the address on the server's subnet for IPv4), or the unspecified address
/// when it names none.
fn chosen_sources(
    cx: &Context,
    servers: &[EngineEndpoint; DNS_MAX_SERVER_COUNT],
    count: usize,
) -> [EngineAddress; DNS_MAX_SERVER_COUNT] {
    let mut sources = [EngineAddress::ZERO; DNS_MAX_SERVER_COUNT];
    let mut at = 0;
    while at < count {
        if let Some(addr) = cx.get_source_address(&ip_from_engine(&servers[at])) {
            sources[at] = engine_address(addr);
        }
        at += 1;
    }
    sources
}

fn collect_sources(
    cx: &Context,
) -> (
    [EngineEndpoint; MAX_SOURCES],
    [EngineAddress; MAX_SOURCES],
    usize,
) {
    let mut sources = [EngineEndpoint::ZERO; MAX_SOURCES];
    let mut unicast = [EngineAddress::ZERO; MAX_SOURCES];
    let mut count = 0usize;
    for cidr in cx.ip_addrs() {
        if count >= MAX_SOURCES {
            break;
        }
        let addr = cidr.address();
        if addr.is_unspecified() {
            continue;
        }
        sources[count] = engine_endpoint(addr, DNS_PORT);
        unicast[count] = engine_address(addr);
        count += 1;
    }
    (sources, unicast, count)
}

fn same_sources(
    a: &[EngineEndpoint; MAX_SOURCES],
    a_count: usize,
    b: &[EngineEndpoint; MAX_SOURCES],
    b_count: usize,
) -> bool {
    if a_count != b_count {
        return false;
    }
    let mut i = 0;
    while i < a_count {
        if !a[i].same(&b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

const fn build_engine_config(
    sources: [EngineEndpoint; MAX_SOURCES],
    unicast: [EngineAddress; MAX_SOURCES],
    source_count: usize,
) -> EngineConfig<MAX_SOURCES, MAX_EXCLUDED> {
    EngineConfig {
        work_limit: MAX_ATTEMPTS as u32,
        max_retained: MAX_RETAINED as u64,
        max_lookups: MAX_LOOKUPS as u32,
        udp_receive: UDP_RECEIVE_SIZE,
        udp_minimum: 2000,
        no_history: 5000,
        retry_limit: 2,
        tcp_wait: 5000,
        server_idle: 1000,
        sources,
        source_count,
        excluded: [0; MAX_EXCLUDED],
        excluded_count: 0,
        unicast,
        unicast_count: source_count,
    }
}
