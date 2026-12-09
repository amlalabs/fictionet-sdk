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
//! - Each query goes out on an ordinary UDP socket of the interface's,
//!   bound to its source port, whose buffers the socket set allocates; a
//!   reply comes back to it through IP and UDP like any other datagram.

#![deny(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::unreachable,
    clippy::todo,
    clippy::unimplemented,
    clippy::arithmetic_side_effects,
    clippy::string_slice
)]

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
    Address as EngineAddress, Config as EngineConfig, Dns, Draw, EdnsMode,
    Endpoint as EngineEndpoint, Input as EngineInput, Lookup as EngineLookup, Name as EngineName,
    Output as EngineOutput, Question as EngineQuestion, Route as EngineRoute, Taken,
};
use fictionet_proto_dns::dns_message::{
    Event, Message as ProtoMessage, Name as ProtoName, ReadMessage, Record as ProtoRecord, Scratch,
    Section,
};

use crate::iface::{
    Context, IFACE_MAX_ADDR_COUNT, Queues, Service, ServiceSockets, SocketHandle, SocketStorage,
    open_kept,
};
use crate::phy::PacketMeta;
use crate::socket::Socket as SetSocket;
#[cfg(feature = "async")]
use crate::socket::WakerRegistration;
use crate::socket::tcp::Slots;
use crate::socket::udp::UdpMetadata;
use crate::storage::ManagedSlice;
use crate::wire::{
    DnsQueryType, IpAddress, IpEndpoint, IpListenEndpoint, Ipv4Address, Ipv6Address,
};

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

/// Maximum wire length of a single outbound DNS query (12-byte header +
/// 255-byte name + 4-byte qtype/qclass + 11-byte EDNS0 OPT <= 282 bytes).
const MAX_DNS_QUERY_WIRE: usize = 512;

/// The queues of the UDP socket a query goes out on: room for the one
/// query sent from its port, and for two replies of the size the resolver
/// offers.
pub(crate) const QUERY_SOCKET: Queues = Queues {
    rx_entries: 2,
    rx_octets: 2 * UDP_RECEIVE_SIZE as usize,
    tx_entries: 1,
    tx_octets: MAX_DNS_QUERY_WIRE,
};

/// What a reply was to the DNS sockets.
pub(crate) enum DnsArrival {
    /// It settled no query.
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
/// removed) is cancelled in the engine, and the UDP sockets its queries
/// went out on are closed on the next poll, before anything is
/// transmitted, which drops what they still held.
///
/// Kept out-of-line from [`Socket`] so `Socket` stays small inside
/// `SocketSet`'s enum.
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
        }
    }

    /// When the engine next needs a poll, in milliseconds.
    pub(crate) const fn poll_at_ms(&self) -> Option<u64> {
        self.wake_ms
    }

    /// Drives the verified DNS engine (`fictionet_engine_dns::Dns`) for
    /// every DNS socket in `sockets`, for one poll: takes the replies the
    /// queries' UDP sockets in `kept` received, drops what queries that
    /// are gone left behind, keeps the engine's source addresses current,
    /// hands new queries to the engine, advances its clock, supplies RFC
    /// 5452 entropy draws, and gives each engine output to the query it
    /// belongs to: a UDP query is sent on a UDP socket bound to its source
    /// port, with its socket's hop limit, a failure fails the query. A UDP
    /// socket no pending query sent from any more is closed, which drops
    /// what it still held.
    ///
    /// Returns `true` if any query state changed.
    pub(crate) fn drive(
        &mut self,
        sockets: &mut Slots<'_, '_>,
        kept: &mut ServiceSockets<'_>,
        cx: &mut Context,
        now_ms: u64,
    ) -> bool {
        let changed = self.drive_engine(sockets, kept, cx, now_ms);
        release(sockets, kept);
        changed
    }

    /// [`Self::drive`] up to closing the UDP sockets no query uses.
    fn drive_engine(
        &mut self,
        sockets: &mut Slots<'_, '_>,
        kept: &mut ServiceSockets<'_>,
        cx: &mut Context,
        now_ms: u64,
    ) -> bool {
        let mut changed = self.take_replies(sockets, kept, now_ms);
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
        changed |= self.submit(sockets, kept, cx, now_ms);
        changed |= self.service(sockets, kept, cx);
        self.wake_ms = self.next_wake(sockets, now_ms);
        changed
    }

    /// Takes every datagram the queries' UDP sockets received, each
    /// through the reply step ([`Self::arrive`]). True if one settled a
    /// query.
    pub(crate) fn take_replies(
        &mut self,
        sockets: &mut Slots<'_, '_>,
        kept: &mut ServiceSockets<'_>,
        now_ms: u64,
    ) -> bool {
        let mut settled = false;
        for socket in kept.iter_mut() {
            if socket.service != Service::Dns {
                continue;
            }
            let port = socket.socket.endpoint().port;
            while let Ok((payload, meta)) = socket.socket.recv() {
                let Some(local) = meta.local_address else {
                    continue;
                };
                let local = IpEndpoint::new(local, port);
                let arrival = self.arrive(sockets, now_ms, local, meta.endpoint, payload);
                settled |= matches!(arrival, DnsArrival::Settled);
            }
        }
        settled
    }

    /// Cancels the engine lookups no pending query owns any more and drops
    /// their queued sends, so nothing more is sent for them.
    fn retract_unowned(&mut self, sockets: &mut Slots<'_, '_>) {
        if let Some(engine) = self.engine.as_mut() {
            let mut at = 0usize;
            while let Some(handle) = engine.handle_at(at) {
                if owner_of(sockets, handle).is_some() {
                    at = at.saturating_add(1);
                } else {
                    let _ = engine.step(EngineInput::Cancel { handle });
                }
            }
        }
        link::retract(sockets, |sockets, owner| owner_of(sockets, owner).is_some());
    }

    /// Builds the engine when there is none or the interface addresses
    /// changed. Every pending query then starts over in the new engine,
    /// keeping its deadline, and the old engine's queued sends are
    /// dropped. False when no engine could be built.
    #[inline(never)]
    fn ensure_engine(
        &mut self,
        sockets: &mut Slots<'_, '_>,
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
    fn submit(
        &mut self,
        sockets: &mut Slots<'_, '_>,
        kept: &mut ServiceSockets<'_>,
        cx: &mut Context,
        now_ms: u64,
    ) -> bool {
        let Some(engine) = self.engine.as_mut() else {
            return false;
        };
        tick_to(engine, self.epoch_ms, now_ms);
        let mut changed = drain(engine, sockets, kept, &mut self.scratch, cx);
        for sock in dns_sockets(sockets) {
            changed |= sock.submit(engine, cx, &mut self.next_handle, self.epoch_ms, now_ms);
        }
        changed
    }

    /// Drains the engine's outputs to the queries they belong to and
    /// gives it entropy draws while a lookup is due now.
    fn service(
        &mut self,
        sockets: &mut Slots<'_, '_>,
        kept: &mut ServiceSockets<'_>,
        cx: &mut Context,
    ) -> bool {
        const MAX_STEPS: usize = MAX_LOOKUPS * 4;
        let Some(engine) = self.engine.as_mut() else {
            return false;
        };
        let mut changed = false;
        let mut steps = 0usize;
        while steps < MAX_STEPS {
            steps = steps.saturating_add(1);
            let drained_any = engine.holds();
            changed |= drain(engine, sockets, kept, &mut self.scratch, cx);
            if !matches!(engine.wake(), Some(w) if w <= engine.now()) {
                break;
            }
            let Some(draw) = free_draw(sockets, kept, cx) else {
                break;
            };
            let _ = engine.step(EngineInput::Entropy {
                id: draw.id,
                port: draw.port,
                case: draw.case,
            });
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
    fn next_wake(&mut self, sockets: &mut Slots<'_, '_>, now_ms: u64) -> Option<u64> {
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

    /// Takes one UDP datagram to `local` from `remote`, which a query's
    /// UDP socket received, through the reply step (`take_reply`).
    fn arrive(
        &mut self,
        sockets: &mut Slots<'_, '_>,
        now_ms: u64,
        local: IpEndpoint,
        remote: IpEndpoint,
        payload: &[u8],
    ) -> DnsArrival {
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
        take_reply(engine, sockets, &route, &msg, payload)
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
    sockets: &mut Slots<'_, '_>,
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
    let Some(SetSocket::Dns(sock)) = sockets.get_mut(socket).and_then(|s| s.socket.as_mut()) else {
        return DnsArrival::Claimed;
    };
    sock.settle(slot, msg, payload);
    let _ = engine.step(EngineInput::Cancel { handle });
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

/// The DNS sockets among `sockets`, in slot order, to read.
fn dns_sockets_ref<'s, 'a>(
    sockets: &'s [SocketStorage<'a>],
) -> impl Iterator<Item = &'s Socket<'a>> {
    sockets.iter().filter_map(|slot| match &slot.socket {
        Some(SetSocket::Dns(sock)) => Some(sock),
        _ => None,
    })
}

/// The most draws [`free_draw`] makes before it gives up.
const DRAWS_MAX: usize = 64;

/// A query ID, a source port and the case bits of the query's name from
/// the interface's DNS keystream, the port one no UDP socket of the set is
/// bound to, neither the caller's nor
/// one the set keeps (another query's): a reply to a port a UDP socket
/// holds goes to that socket, never to this query (RFC 5452 section 9.2:
/// ports "from the range of available ports"). Ports a socket holds are
/// drawn again, which keeps the free ports equally likely. None when no
/// free port came up.
fn free_draw(
    sockets: &[SocketStorage<'_>],
    kept: &ServiceSockets<'_>,
    cx: &mut Context,
) -> Option<Draw> {
    let mut tries = 0usize;
    while tries < DRAWS_MAX {
        tries = tries.saturating_add(1);
        let draw = cx.dns_draw()?;
        let port = draw.port;
        if !udp_bound(sockets, port) && !kept.iter().any(|k| k.socket.endpoint().port == port) {
            return Some(draw);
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
    for (at, slot_storage) in sockets.iter().enumerate() {
        if let Some(SetSocket::Dns(sock)) = &slot_storage.socket
            && let Some(slot) = sock.find_lookup(handle)
        {
            return Some((at, slot));
        }
    }
    None
}

/// Gives every queued engine output to the query it belongs to. True if a
/// query changed or a datagram was queued.
fn drain(
    engine: &mut DnsEngine,
    sockets: &mut Slots<'_, '_>,
    kept: &mut ServiceSockets<'_>,
    scratch: &mut Scratch,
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
            other => changed |= dispatch(sockets, kept, scratch, &other),
        }
    }
    changed
}

/// Moves the engine's clock, which started at `epoch_ms`, to `now_ms`.
fn tick_to(engine: &mut DnsEngine, epoch_ms: u64, now_ms: u64) {
    let target_now = now_ms.saturating_sub(epoch_ms);
    if target_now > engine.now() {
        let elapsed = target_now.saturating_sub(engine.now());
        let _ = engine.step(EngineInput::Tick {
            elapsed_ms: elapsed,
        });
    }
}

/// Gives one engine output to the query it belongs to: a UDP query is
/// recorded on it and sent, with its socket's hop limit, on a UDP socket
/// bound to its source address and port, a failure fails it. An output
/// of a lookup no query owns is dropped. True if a query changed.
fn dispatch(
    sockets: &mut Slots<'_, '_>,
    kept: &mut ServiceSockets<'_>,
    scratch: &mut Scratch,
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
            let Some(SetSocket::Dns(sock)) = sockets.get_mut(at).and_then(|s| s.socket.as_mut())
            else {
                return false;
            };
            let mut wire_buf = [0u8; MAX_DNS_QUERY_WIRE];
            let Some(len) = query_wire(*id, question, *opt, scratch, &mut wire_buf) else {
                return false;
            };
            let Some(wire_bytes) = wire_buf.get(..len) else {
                return false;
            };
            let from = IpListenEndpoint {
                addr: Some(ip_from_engine(local)),
                port: local.port,
            };
            let Some(place) = query_socket(kept, from) else {
                // No room for another query socket: the query fails, and
                // holds no port.
                return sock.fail(slot);
            };
            sock.record_attempt(slot, local.port);
            let Some(entry) = kept.get_mut(place) else {
                return false;
            };
            let socket = &mut entry.socket;
            socket.set_hop_limit(sock.hop_limit);
            let to = UdpMetadata {
                endpoint: IpEndpoint::new(ip_from_engine(remote), remote.port),
                local_address: Some(ip_from_engine(local)),
                meta: PacketMeta::default(),
            };
            let _ = socket.send_slice(wire_bytes, to);
            false
        }
        EngineOutput::Failed { handle, .. } => {
            let Some((at, slot)) = owner_of(sockets, *handle) else {
                return false;
            };
            let Some(SetSocket::Dns(sock)) = sockets.get_mut(at).and_then(|s| s.socket.as_mut())
            else {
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

/// The most UDP sockets the queries hold at once: each lookup the engine
/// runs sends at most once to each of its servers, from a port of its own.
pub(crate) const QUERY_SOCKETS_MAX: usize = MAX_LOOKUPS * MAX_ATTEMPTS;

/// The place of the UDP socket a query sends from `from` on: the one the
/// query already holds there, else a new one bound to it, unless the
/// queries hold [`QUERY_SOCKETS_MAX`] already.
fn query_socket(kept: &mut ServiceSockets<'_>, from: IpListenEndpoint) -> Option<usize> {
    if let Some(at) = kept
        .iter()
        .position(|k| (k.service == Service::Dns) && (k.socket.endpoint() == from))
    {
        return Some(at);
    }
    if kept.iter().filter(|k| k.service == Service::Dns).count() >= QUERY_SOCKETS_MAX {
        return None;
    }
    open_kept(kept, Service::Dns, from, QUERY_SOCKET)
}

/// Closes each UDP socket of the queries that no pending query sent from
/// any more (cancelled, settled, failed, or its socket removed), which
/// drops what it still held: nothing more is sent for those queries.
fn release(sockets: &[SocketStorage<'_>], kept: &mut ServiceSockets<'_>) {
    for socket in kept.iter_mut() {
        if socket.service != Service::Dns {
            continue;
        }
        let port = socket.socket.endpoint().port;
        if !dns_sockets_ref(sockets).any(|sock| sock.uses_port(port)) {
            socket.socket.close();
            socket.service = Service::Free;
        }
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
    #[allow(clippy::indexing_slicing)]
    pub const fn push(&mut self, addr: IpAddress) -> Result<(), IpAddress> {
        if self.len >= DNS_MAX_RESULT_COUNT {
            return Err(addr);
        }
        self.items[self.len] = addr;
        self.len = self.len.saturating_add(1);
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
        let len = self.len.min(self.items.len());
        self.items.get(..len).unwrap_or(&[])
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
    /// Returns the address at `index`.
    ///
    /// # Panics
    ///
    /// Panics if `index >= self.len()`.
    #[allow(clippy::indexing_slicing)]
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
        let item = *self.result.items.get(self.at)?;
        self.at = self.at.saturating_add(1);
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

    fn record_attempt(&mut self, port: u16) {
        if let Some(slot) = self.ports.get_mut(self.sent_count) {
            *slot = port;
            self.sent_count = self.sent_count.saturating_add(1);
        } else {
            // Overwrite oldest attempt if more than MAX_ATTEMPTS were recorded.
            let len = self.ports.len();
            crate::storage::shift_left(&mut self.ports, 1, len, 0);
            if let Some(last) = self.ports.last_mut() {
                *last = port;
            }
        }
    }

    fn uses_port(&self, port: u16) -> bool {
        let len = self.sent_count.min(self.ports.len());
        self.ports.get(..len).unwrap_or(&[]).contains(&port)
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
            .field("servers", &self.servers())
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
    #[allow(clippy::indexing_slicing)]
    pub const fn update_servers(&mut self, servers: &[IpAddress]) {
        let count = if servers.len() > DNS_MAX_SERVER_COUNT {
            DNS_MAX_SERVER_COUNT
        } else {
            servers.len()
        };
        let mut i = 0usize;
        while i < count {
            self.servers[i] = servers[i];
            i = i.saturating_add(1);
        }
        self.server_count = count;
    }

    /// Returns the configured DNS servers.
    #[must_use]
    pub fn servers(&self) -> &[IpAddress] {
        let len = self.server_count.min(self.servers.len());
        self.servers.get(..len).unwrap_or(&[])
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
    #[allow(clippy::panic)]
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
        let raw = wire.get(..wire_len).ok_or(StartQueryError::NameTooLong)?;
        self.start_query_raw(cx, raw, query_type)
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

        let Some(slot) = self.queries.get_mut(slot_idx) else {
            return Err(StartQueryError::NoFreeSlot);
        };
        *slot = Some(DnsQuery {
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
    #[allow(clippy::indexing_slicing, clippy::expect_used)]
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
    #[allow(clippy::indexing_slicing, clippy::expect_used)]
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
    #[allow(clippy::indexing_slicing, clippy::panic)]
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
    #[allow(clippy::indexing_slicing, clippy::expect_used)]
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
        self.queries.iter().any(|slot| {
            matches!(
                slot,
                Some(DnsQuery {
                    state: QueryState::Pending(pq),
                    ..
                }) if pq.uses_port(port)
            )
        })
    }

    /// Detaches every pending query from its engine lookup: each starts
    /// over, keeping its deadline, when it is next handed to an engine.
    /// Used when the engine is rebuilt.
    fn restart_lookups(&mut self) {
        for slot in self.queries.iter_mut() {
            if let Some(DnsQuery {
                state: QueryState::Pending(pq),
                ..
            }) = slot
            {
                pq.engine_handle = None;
                pq.sent_count = 0;
            }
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
        let mut count = 0usize;
        for &addr in self.servers() {
            let server = engine_endpoint(addr, DNS_PORT);
            let repeated = servers
                .get(..count)
                .is_some_and(|existing| existing.iter().any(|s| s.same(&server)));
            if !addr.is_unspecified()
                && !repeated
                && let Some(slot) = servers.get_mut(count)
            {
                *slot = server;
                count = count.saturating_add(1);
            }
        }
        (servers, count)
    }

    fn find_free_slot(&self) -> Option<usize> {
        self.queries.iter().position(Option::is_none)
    }

    fn has_pending_queries(&self) -> bool {
        self.queries.iter().any(|slot| {
            matches!(
                slot,
                Some(DnsQuery {
                    state: QueryState::Pending(_),
                    ..
                })
            )
        })
    }

    /// The query slot of the pending query whose lookup has engine handle
    /// `handle`.
    fn find_lookup(&self, handle: u64) -> Option<usize> {
        self.queries.iter().position(|slot| {
            matches!(
                slot,
                Some(DnsQuery {
                    state: QueryState::Pending(pq),
                    ..
                }) if pq.engine_handle == Some(handle)
            )
        })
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
        let mut i = 0usize;
        while i < self.queries.len() {
            if let Some(Some(DnsQuery {
                state: QueryState::Pending(pq),
                ..
            })) = self.queries.get_mut(i)
            {
                pq.start_clock(now_ms);
            }
            let to_submit = match self.queries.get(i) {
                Some(Some(DnsQuery {
                    state: QueryState::Pending(pq),
                    ..
                })) if pq.engine_handle.is_none() => Some(*pq),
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
                    if let Some(Some(DnsQuery {
                        state: QueryState::Pending(slot_pq),
                        ..
                    })) = self.queries.get_mut(i)
                    {
                        slot_pq.engine_handle = Some(handle);
                    }
                } else if pq.deadline() <= now_ms {
                    changed |= self.fail(i);
                }
            }
            i = i.saturating_add(1);
        }
        changed
    }

    /// The earliest deadline of the pending queries the engine has not
    /// taken.
    fn earliest_waiting_deadline(&self) -> Option<u64> {
        let mut earliest: Option<u64> = None;
        for slot in self.queries.iter() {
            if let Some(DnsQuery {
                state: QueryState::Pending(pq),
                ..
            }) = slot
                && pq.engine_handle.is_none()
                && earliest.is_none_or(|e| pq.deadline() < e)
            {
                earliest = Some(pq.deadline());
            }
        }
        earliest
    }

    /// Records a send of the pending query in slot `slot` from local port
    /// `port`, so a reply to that port reaches the DNS sockets.
    fn record_attempt(&mut self, slot: usize, port: u16) {
        if let Some(Some(DnsQuery {
            state: QueryState::Pending(pq),
            ..
        })) = self.queries.get_mut(slot)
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
            self.queries.get(slot),
            Some(Some(DnsQuery {
                state: QueryState::Pending(_),
                ..
            }))
        );
        if pending && let Some(Some(q)) = self.queries.get_mut(slot) {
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
        let (start_name, qtype) = match self.queries.get(slot) {
            Some(Some(DnsQuery {
                state: QueryState::Pending(pq),
                ..
            })) => (pq.name, pq.qtype),
            _ => return false,
        };
        let new_state = match extract_addresses(msg, payload, start_name, qtype) {
            None => QueryState::Failure(QueryFailureReason::NoAnswer),
            Some(addresses) if addresses.is_empty() => {
                QueryState::Failure(QueryFailureReason::NoData)
            }
            Some(addresses) => QueryState::Completed(addresses),
        };
        if let Some(Some(q)) = self.queries.get_mut(slot) {
            q.set_state(new_state);
        }
        true
    }

    fn fail_queries_without_servers(&mut self) -> bool {
        let mut changed = false;
        let mut idx = 0usize;
        while idx < self.queries.len() {
            let no_servers = matches!(
                self.queries.get(idx),
                Some(Some(DnsQuery {
                    state: QueryState::Pending(pq),
                    ..
                })) if pq.server_count == 0
            );
            if no_servers {
                changed |= self.fail(idx);
            }
            idx = idx.saturating_add(1);
        }
        changed
    }

    fn fail_all_pending(&mut self) -> bool {
        let mut changed = false;
        let mut i = 0usize;
        while i < self.queries.len() {
            changed |= self.fail(i);
            i = i.saturating_add(1);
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
        self.at = self.at.saturating_add(1);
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

fn push_decoded_record(
    msg: &mut Reply<'_>,
    rec_count: &mut usize,
    section: Section,
    r: ProtoRecord,
) -> Option<()> {
    let slot = msg.records.get_mut(*rec_count)?;
    *slot = EngineRecord {
        name_at: r.name.wire.start as u16,
        kind: r.kind,
        class: r.class,
        ttl: r.ttl,
        data_start: r.data.start as u16,
        data_end: r.data.end as u16,
    };
    *rec_count = rec_count.saturating_add(1);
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
    let answers = msg.records.get(..answer_count).unwrap_or(&msg.records);

    // First resolve any in-packet CNAME chain cleanly (even if out of order):
    // the chain ends at a name with no alias; a name with an alias after
    // MAX_CNAME_HOPS of them (a longer chain, or a loop) gives no result.
    let mut hops = 0usize;
    loop {
        let mut alias = None;
        for &rec in answers {
            if rec.class == CLASS_IN
                && rec.kind == DnsQueryType::Cname.to_u16()
                && msg.name_is(rec.name_at as usize, &target)
                && let Some(next_name) =
                    expand_wire_name(payload, rec.data_start as usize, rec.data_end as usize)
            {
                alias = Some(next_name);
                break;
            }
        }
        let Some(next_name) = alias else {
            break;
        };
        if hops == MAX_CNAME_HOPS {
            return None;
        }
        target = next_name;
        hops = hops.saturating_add(1);
    }

    // Collect matching A or AAAA records for the resolved target name.
    for &rec in answers {
        if rec.class == CLASS_IN && msg.name_is(rec.name_at as usize, &target) {
            let start = rec.data_start as usize;
            let end = rec.data_end as usize;
            if let Some(rdata) = payload.get(start..end) {
                match (qtype, rec.kind, rdata.len()) {
                    (DnsQueryType::A, 1, 4) => {
                        if let Some(octets) = crate::storage::copy_array::<4>(rdata) {
                            let _ = result.push(IpAddress::Ipv4(Ipv4Address::from_octets(octets)));
                        }
                    }
                    (DnsQueryType::Aaaa, 28, 16) => {
                        if let Some(octets) = crate::storage::copy_array::<16>(rdata) {
                            let _ = result.push(IpAddress::Ipv6(Ipv6Address::from(octets)));
                        }
                    }
                    _ => {}
                }
            }
        }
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
        let needed = len
            .checked_add(1)?
            .checked_add(label.len())?
            .checked_add(1)?;
        if needed > DNS_MAX_NAME_SIZE {
            return None;
        }
        *wire.get_mut(len)? = label.len() as u8;
        len = len.saturating_add(1);
        let next = len.checked_add(label.len())?;
        let dst = wire.get_mut(len..next)?;
        let _ = crate::storage::copy_prefix(dst, label);
        len = next;
    }
    *wire.get_mut(len)? = 0;
    len = len.saturating_add(1);
    let name = EngineName::from_wire(wire.get(..len)?)?;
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
    if bytes.last() == Some(&b'.') {
        let trimmed = bytes.len().saturating_sub(1);
        bytes = bytes.get(..trimmed).unwrap_or(&[]);
        if bytes.is_empty() {
            return Err(StartQueryError::InvalidName);
        }
    }

    let mut pos = 0usize;
    for label in bytes.split(|&b| b == b'.') {
        if label.is_empty() || label.len() > 63 {
            return Err(StartQueryError::InvalidName);
        }
        let needed = pos
            .checked_add(1)
            .and_then(|n| n.checked_add(label.len()))
            .and_then(|n| n.checked_add(1))
            .ok_or(StartQueryError::NameTooLong)?;
        if needed > DNS_MAX_NAME_SIZE {
            return Err(StartQueryError::NameTooLong);
        }
        let len_slot = out.get_mut(pos).ok_or(StartQueryError::NameTooLong)?;
        *len_slot = label.len() as u8;
        pos = pos.saturating_add(1);
        let next = pos
            .checked_add(label.len())
            .ok_or(StartQueryError::NameTooLong)?;
        let dst = out.get_mut(pos..next).ok_or(StartQueryError::NameTooLong)?;
        let _ = crate::storage::copy_prefix(dst, label);
        pos = next;
    }
    let nul_slot = out.get_mut(pos).ok_or(StartQueryError::NameTooLong)?;
    *nul_slot = 0;
    pos = pos.saturating_add(1);
    Ok(pos)
}

pub(crate) const fn engine_endpoint(addr: IpAddress, port: u16) -> EngineEndpoint {
    match addr {
        IpAddress::Ipv4(v4) => {
            let [a, b, c, d] = v4.octets();
            EngineEndpoint {
                addr: [a, b, c, d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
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
            let [a, b, c, d] = v4.octets();
            EngineAddress {
                addr: [a, b, c, d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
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
        let [a, b, c, d, ..] = ep.addr;
        IpAddress::Ipv4(Ipv4Address::new(a, b, c, d))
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
    for (slot, server) in sources.iter_mut().zip(servers.iter()).take(count) {
        if let Some(addr) = cx.get_source_address(&ip_from_engine(server)) {
            *slot = engine_address(addr);
        }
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
        let addr = cidr.address();
        if addr.is_unspecified() {
            continue;
        }
        if let (Some(src_slot), Some(uni_slot)) = (sources.get_mut(count), unicast.get_mut(count)) {
            *src_slot = engine_endpoint(addr, DNS_PORT);
            *uni_slot = engine_address(addr);
            count = count.saturating_add(1);
        } else {
            break;
        }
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
    a.iter()
        .zip(b.iter())
        .take(a_count)
        .all(|(left, right)| left.same(right))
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
        udp_minimum: fictionet_engine_dns::UDP_MINIMUM_LOWER_MS,
        no_history: fictionet_engine_dns::NO_HISTORY_LOWER_MS,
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

#[cfg(kani)]
#[allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::arithmetic_side_effects,
    clippy::string_slice
)]
mod kani_proofs {
    use super::*;

    #[kani::proof]
    #[kani::unwind(10)]
    fn kani_pending_query_record_attempt_no_panic() {
        let mut pq = PendingQuery {
            engine_handle: None,
            name: EngineName::from_wire(b"\x01a\x00").unwrap(),
            qtype: DnsQueryType::A,
            budget_ms: 1000,
            deadline_ms: None,
            servers: [EngineEndpoint::ZERO; DNS_MAX_SERVER_COUNT],
            server_count: 0,
            ports: [0; MAX_ATTEMPTS],
            sent_count: kani::any(),
        };
        let port: u16 = kani::any();
        pq.record_attempt(port);
        let _ = pq.uses_port(port);
    }

    #[kani::proof]
    #[kani::unwind(10)]
    fn kani_expand_wire_name_arbitrary_bytes_no_panic() {
        let payload: [u8; 8] = kani::any();
        let start: usize = kani::any();
        let end: usize = kani::any();
        let _ = expand_wire_name(&payload, start, end);
    }
}

#[cfg(test)]
#[allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::arithmetic_side_effects,
    clippy::string_slice
)]
mod tests {
    use alloc::vec::Vec;

    use super::{QUERY_SOCKET, QUERY_SOCKETS_MAX, free_draw, query_socket};
    use crate::iface::{Context, IpAddrs, Routes, Service, ServiceSockets, reserve_kept};
    use crate::time::Instant;
    use crate::wire::{IpAddress, IpListenEndpoint};

    fn reserved_kept() -> ServiceSockets<'static> {
        let mut kept = Vec::new();
        reserve_kept(&mut kept, QUERY_SOCKETS_MAX, QUERY_SOCKET);
        kept
    }

    /// A context whose DNS keystream is the seed's.
    fn context(seed: u64) -> Context {
        let mut key = [5; 32];
        key[..8].copy_from_slice(&seed.to_le_bytes());
        Context {
            now: Instant::from_millis(0),
            device_ip_mtu: 0,
            addrs: IpAddrs::new(),
            routes: Routes::default(),
            tcp_key: [0; 32],
            cookie_key: None,
            ports: fictionet_core::Stream::new([2; 32]),
            due: false,
            dns_stream: fictionet_core::Stream::new(key),
            #[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
            dhcp_stream: fictionet_core::Stream::new([4; 32]),
        }
    }

    fn from(port: u16) -> IpListenEndpoint {
        IpListenEndpoint {
            addr: Some(IpAddress::v4(10, 0, 0, 1)),
            port,
        }
    }

    #[test]
    fn each_outstanding_query_port_has_one_bound_socket() {
        // Concurrent queries hold distinct bindings; a second send from a
        // port a query holds reuses its binding.
        let mut kept = reserved_kept();
        let a = query_socket(&mut kept, from(40_000)).unwrap();
        let b = query_socket(&mut kept, from(40_001)).unwrap();
        assert_ne!(a, b);
        assert_eq!(query_socket(&mut kept, from(40_000)), Some(a));
        assert_eq!(kept.iter().filter(|k| k.service == Service::Dns).count(), 2);
        assert_eq!(kept[a].socket.endpoint(), from(40_000));
        assert_eq!(kept[b].socket.endpoint(), from(40_001));
    }

    #[test]
    fn a_released_query_socket_is_reused() {
        let mut kept = reserved_kept();
        let a = query_socket(&mut kept, from(40_000)).unwrap();
        kept[a].socket.close();
        kept[a].service = Service::Free;
        let b = query_socket(&mut kept, from(41_000)).unwrap();
        assert_eq!(b, a);
        assert_eq!(kept.iter().filter(|k| k.service == Service::Dns).count(), 1);
        assert_eq!(kept[b].socket.endpoint(), from(41_000));
    }

    #[test]
    fn query_sockets_are_bounded_and_exhaustion_reserves_nothing() {
        let mut kept = reserved_kept();
        let mut port = 50_000;
        for _ in 0..QUERY_SOCKETS_MAX {
            assert!(query_socket(&mut kept, from(port)).is_some());
            port += 1;
        }
        assert_eq!(query_socket(&mut kept, from(port)), None);
        assert_eq!(kept.len(), QUERY_SOCKETS_MAX);
        assert!(kept.iter().all(|k| k.socket.endpoint().port != port));
        // A port a query already holds still has its socket.
        assert!(query_socket(&mut kept, from(50_000)).is_some());
    }

    #[test]
    fn a_port_another_query_holds_is_drawn_again() {
        // The first draw of the keystream, then the same keystream with a
        // query socket already on that port: the draw skips it.
        let first = context(7).dns_draw().unwrap();
        let (id, port) = (first.id, first.port);
        let mut kept = reserved_kept();
        query_socket(&mut kept, from(port)).unwrap();
        let mut cx = context(7);
        let again = free_draw(&[], &kept, &mut cx).unwrap();
        let (id2, port2) = (again.id, again.port);
        assert_ne!(port2, port);
        assert_ne!((id2, port2), (id, port));
    }
}
