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
use fictionet_codec::{Emit, Parse, SM, Source};
use fictionet_core::Time;
use fictionet_engine_dns::message::{Message as EngineMessage, Octets, Record as EngineRecord};
use fictionet_engine_dns::{
    Address as EngineAddress, Config as EngineConfig, Dns, EdnsMode, Endpoint as EngineEndpoint,
    Input as EngineInput, Lookup as EngineLookup, Name as EngineName, Output as EngineOutput,
    Question as EngineQuestion, Route as EngineRoute,
};
use fictionet_proto_dns::dns_message::{
    Event, Message as ProtoMessage, Name as ProtoName, Question as ProtoQuestion, ReadMessage,
    Record as ProtoRecord, Scratch, Section,
};

use crate::iface::{Context, IFACE_MAX_ADDR_COUNT};
#[cfg(feature = "async")]
use crate::socket::WakerRegistration;
use crate::storage::ManagedSlice;
use crate::wire::{DnsQueryType, IpAddress, IpEndpoint, Ipv4Address, Ipv6Address};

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

/// Maximum work units / in-flight transmissions per lookup.
const MAX_ATTEMPTS: usize = 3;

/// Engine table size for connections and queued outputs:
/// `MAX_LOOKUPS * (2 * MAX_ATTEMPTS + 1) = 28 <= 30`.
const MAX_RETAINED: usize = 30;

/// Maximum local source addresses passed to the DNS engine.
const MAX_SOURCES: usize = IFACE_MAX_ADDR_COUNT;

/// Excluded port table capacity (unused by default, 0 excluded).
const MAX_EXCLUDED: usize = 1;

/// Maximum records accepted in a decoded UDP DNS response.
/// A 1232-octet UDP reply holds at most `(1232 - 12) / 11 = 110` records.
const MAX_RECORDS: usize = 128;

/// Maximum UDP DNS message length offered via EDNS0 (DNS Flag Day 2020 / RFC 6891).
const UDP_RECEIVE_SIZE: u16 = 1232;

/// Fixed-capacity, allocation-free packet buffer implementing
/// `fictionet_engine_dns::message::Octets`.
pub struct PacketBuf {
    bytes: [u8; UDP_RECEIVE_SIZE as usize],
    len: usize,
}

impl PacketBuf {
    fn from_slice(src: &[u8]) -> Option<Self> {
        if src.len() > UDP_RECEIVE_SIZE as usize {
            return None;
        }
        let mut bytes = [0u8; UDP_RECEIVE_SIZE as usize];
        bytes[..src.len()].copy_from_slice(src);
        Some(Self {
            bytes,
            len: src.len(),
        })
    }
}

impl Octets for PacketBuf {
    fn octets(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

/// Per-server timeout budget in milliseconds (matches smoltcp's 10 s per server).
const TIMEOUT_PER_SERVER_MS: u64 = 10_000;

/// Maximum total timeout budget per query in milliseconds.
const MAX_QUERY_TIMEOUT_MS: u64 = 30_000;

/// DNS Internet class (`IN`, RFC 1035 section 3.2.4).
const CLASS_IN: u16 = 1;

/// Standard query flags with Recursion Desired (`RD`, RFC 1035 section 4.1.1).
const FLAGS_RD: u16 = 0x0100;

/// EDNS0 OPT pseudo-record type (RFC 6891 section 6.1.1).
const TYPE_OPT: u16 = 41;

/// Maximum CNAME chain hops followed inside a single reply (loop guard).
const MAX_CNAME_HOPS: usize = 16;

/// The concrete `fictionet_engine_dns::Dns` engine backing DNS sockets.
pub type DnsEngine = Dns<
    PacketBuf,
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

/// One queued outbound DNS UDP query waiting to be framed through IP/link.
#[derive(Clone, Copy)]
pub(crate) struct DnsTxItem {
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

    pub(crate) fn push(
        &mut self,
        local_ip: IpAddress,
        local_port: u16,
        remote_ip: IpAddress,
        remote_port: u16,
        hop_limit: Option<u8>,
        payload: &[u8],
    ) -> bool {
        if self.len >= MAX_DNS_TX_QUEUE || payload.len() > MAX_DNS_QUERY_WIRE {
            return false;
        }
        let slot = (self.head + self.len) % MAX_DNS_TX_QUEUE;
        let item = &mut self.items[slot];
        item.local_ip = local_ip;
        item.local_port = local_port;
        item.remote_ip = remote_ip;
        item.remote_port = remote_port;
        item.hop_limit = hop_limit;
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
}

/// Reusable, allocation-free DNS engine and wire-codec scratchpad.
///
/// Kept out-of-line from [`Socket`] so `Socket` stays small inside
/// `SocketSet`'s enum while `dns.rs` itself remains `#![no_std]` and
/// free of heap allocation.
pub struct DnsRuntime {
    engine: Option<DnsEngine>,
    epoch_ms: u64,
    sources: [EngineEndpoint; MAX_SOURCES],
    source_count: usize,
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
            parser: ProtoMessage::parser(),
            scratch: Scratch::new(),
            tx_queue: DnsTxQueue::new(),
        }
    }

    /// Resets the engine so its next tick builds a fresh instance from the
    /// current interface addresses.
    const fn reset_engine(&mut self) {
        self.engine = None;
        self.source_count = 0;
    }
}

impl Default for DnsRuntime {
    fn default() -> Self {
        Self::new()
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
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GetQueryResultError {
    /// The query has not finished yet.
    Pending,
    /// The query failed (timeout, NXDOMAIN, NODATA, or no usable server).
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
    Failure,
}

#[derive(Clone, Copy)]
struct PendingQuery {
    engine_handle: u64,
    name: EngineName,
    qtype: DnsQueryType,
    submitted: bool,
    deadline_ms: u64,
    servers: [EngineEndpoint; DNS_MAX_SERVER_COUNT],
    server_count: usize,
    ports: [u16; MAX_ATTEMPTS],
    txids: [u16; MAX_ATTEMPTS],
    sent_count: usize,
}

impl fmt::Debug for PendingQuery {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PendingQuery")
            .field("engine_handle", &self.engine_handle)
            .field("qtype", &self.qtype)
            .field("submitted", &self.submitted)
            .field("deadline_ms", &self.deadline_ms)
            .field("sent_count", &self.sent_count)
            .finish_non_exhaustive()
    }
}

impl PendingQuery {
    const fn record_attempt(&mut self, port: u16, txid: u16) {
        if self.sent_count < MAX_ATTEMPTS {
            self.ports[self.sent_count] = port;
            self.txids[self.sent_count] = txid;
            self.sent_count += 1;
        } else {
            // Overwrite oldest attempt if more than MAX_ATTEMPTS were recorded.
            let mut i = 1;
            while i < MAX_ATTEMPTS {
                self.ports[i - 1] = self.ports[i];
                self.txids[i - 1] = self.txids[i];
                i += 1;
            }
            self.ports[MAX_ATTEMPTS - 1] = port;
            self.txids[MAX_ATTEMPTS - 1] = txid;
        }
    }

    const fn matches_attempt(&self, port: u16, txid: u16) -> bool {
        let mut i = 0;
        while i < self.sent_count {
            if self.ports[i] == port && self.txids[i] == txid {
                return true;
            }
            i += 1;
        }
        false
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
    next_handle: u64,
    next_poll_ms: Option<u64>,
    engine_dirty: bool,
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
            next_handle: 1,
            next_poll_ms: None,
            engine_dirty: false,
        };
        sock.update_servers(servers);
        sock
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
        cx: &mut Context,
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

        let mut servers = [EngineEndpoint::ZERO; DNS_MAX_SERVER_COUNT];
        let mut server_count = 0;
        let mut i = 0;
        while i < self.server_count {
            let addr = self.servers[i];
            if !addr.is_unspecified() {
                servers[server_count] = engine_endpoint(addr, DNS_PORT);
                server_count += 1;
            }
            i += 1;
        }

        let now_ms = cx.now_ms();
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

        let engine_handle = self.next_handle;
        self.next_handle = self.next_handle.wrapping_add(1);
        if self.next_handle == 0 {
            self.next_handle = 1;
        }

        self.queries[slot_idx] = Some(DnsQuery {
            state: QueryState::Pending(PendingQuery {
                engine_handle,
                name,
                qtype: query_type,
                submitted: false,
                deadline_ms: now_ms.saturating_add(budget),
                servers,
                server_count,
                ports: [0; MAX_ATTEMPTS],
                txids: [0; MAX_ATTEMPTS],
                sent_count: 0,
            }),
            #[cfg(feature = "async")]
            waker: WakerRegistration::new(),
        });
        self.next_poll_ms = Some(now_ms);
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
            QueryState::Failure => {
                *slot = None;
                Err(GetQueryResultError::Failed)
            }
        }
    }

    /// Cancels an in-progress or finished query and frees its slot.
    ///
    /// # Panics
    ///
    /// Panics if `handle` refers to an already free or out-of-bounds slot.
    pub fn cancel_query(&mut self, handle: QueryHandle) {
        let slot = &mut self.queries[handle.0];
        assert!(slot.is_some(), "canceling DNS query in a free slot");
        *slot = None;
        self.engine_dirty = true;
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

    /// Earliest poll time in milliseconds needed by this socket, if any.
    #[must_use]
    pub(crate) const fn poll_at_ms(&self) -> Option<u64> {
        self.next_poll_ms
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

    /// Processes one received UDP datagram through the verified DNS codec
    /// (`ReadMessage`) and verified engine reply matcher (`Dns::reply_lookup`).
    ///
    /// Returns `true` if a query changed state.
    pub(crate) fn process_reply(
        &mut self,
        runtime: &mut DnsRuntime,
        now_ms: u64,
        local: IpEndpoint,
        remote: IpEndpoint,
        payload: &[u8],
    ) -> bool {
        let Some(engine) = runtime.engine.as_mut() else {
            return false;
        };

        // Sync engine clock to `now_ms` before checking lookup deadlines.
        let target_now = now_ms.saturating_sub(runtime.epoch_ms);
        if target_now > engine.now() {
            let elapsed = target_now - engine.now();
            let _ = engine.step(EngineInput::Tick {
                elapsed_ms: elapsed,
            });
        }

        // Decode with the zero-axiom verified DNS wire parser.
        let Some(eng_msg) = decode_reply(&mut runtime.parser, payload) else {
            return false;
        };

        let route = EngineRoute::Udp {
            local: engine_endpoint(local.addr, local.port),
            remote: engine_endpoint(remote.addr, remote.port),
        };

        // Verified reply match: QR=1, OPCODE=0, route, TXID, offered UDP size,
        // lookup deadline, and question match (RFC 5452 §9.1, RFC 6891 §6.2).
        let matched_pos = engine.reply_lookup(&route, &eng_msg);
        if matched_pos >= engine.lookups() {
            return false;
        }

        let txid = eng_msg.id();
        let Some(slot_idx) = self.find_matching_pending(local.port, txid, &eng_msg) else {
            return false;
        };

        // RFC 2181 §9: a truncated UDP response MUST NOT be treated as complete.
        if eng_msg.truncated() {
            if let Some(q) = self.queries[slot_idx].as_mut() {
                q.set_state(QueryState::Failure);
            }
            self.finish_cleanup(runtime);
            return true;
        }

        let rcode = eng_msg.full_rcode();
        if rcode == 3 {
            // NXDOMAIN: authoritative non-existence.
            if let Some(q) = self.queries[slot_idx].as_mut() {
                q.set_state(QueryState::Failure);
            }
            self.finish_cleanup(runtime);
            return true;
        }
        if rcode != 0 {
            // Transient server error (SERVFAIL, FORMERR, REFUSED, etc.):
            // leave pending so the engine retries the next server or times out.
            return false;
        }

        let (start_name, qtype) = match &self.queries[slot_idx] {
            Some(DnsQuery {
                state: QueryState::Pending(pq),
                ..
            }) => (pq.name, pq.qtype),
            _ => return false,
        };

        let addresses = extract_addresses(&eng_msg, payload, start_name, qtype);
        let new_state = if addresses.is_empty() {
            QueryState::Failure
        } else {
            QueryState::Completed(addresses)
        };
        if let Some(q) = self.queries[slot_idx].as_mut() {
            q.set_state(new_state);
        }
        self.finish_cleanup(runtime);
        true
    }

    fn find_matching_pending(
        &self,
        local_port: u16,
        txid: u16,
        msg: &EngineMessage<PacketBuf, MAX_RECORDS>,
    ) -> Option<usize> {
        let mut i = 0;
        while i < self.queries.len() {
            if let Some(DnsQuery {
                state: QueryState::Pending(pq),
                ..
            }) = &self.queries[i]
                && pq.matches_attempt(local_port, txid)
                && msg.question_is(&pq.name, pq.qtype.to_u16(), CLASS_IN)
            {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    fn finish_cleanup(&mut self, runtime: &mut DnsRuntime) {
        self.engine_dirty = true;
        if !self.has_pending_queries() {
            runtime.reset_engine();
            self.next_poll_ms = None;
            self.engine_dirty = false;
        }
    }

    /// Drives the verified DNS engine (`fictionet_engine_dns::Dns`) for one
    /// poll cycle: initializes/syncs source addresses, submits new pending
    /// queries, advances the engine clock, supplies RFC 5452 entropy draws,
    /// encodes and queues outgoing UDP queries into `runtime.tx_queue`, and
    /// handles engine timeouts/failures.
    ///
    /// Returns `true` if any query state changed or any datagram was queued.
    pub(crate) fn drive(
        &mut self,
        runtime: &mut DnsRuntime,
        cx: &mut Context,
        now_ms: u64,
    ) -> bool {
        if !self.has_pending_queries() {
            if self.engine_dirty || runtime.engine.is_some() {
                runtime.reset_engine();
                self.engine_dirty = false;
            }
            self.next_poll_ms = None;
            return false;
        }

        let mut changed = self.fail_queries_without_servers();
        if !self.has_pending_queries() {
            self.finish_cleanup(runtime);
            return changed;
        }

        let (sources, unicast, source_count) = collect_sources(cx);
        if source_count == 0 {
            changed |= self.fail_all_pending();
            self.finish_cleanup(runtime);
            return changed;
        }

        if !self.ensure_engine(runtime, sources, unicast, source_count, now_ms) {
            return changed;
        }

        self.sync_clock_and_submit(runtime, now_ms);
        changed |= self.service_engine(runtime, cx);

        if self.has_pending_queries() {
            self.next_poll_ms = runtime
                .engine
                .as_mut()
                .and_then(Dns::wake)
                .map(|w| runtime.epoch_ms.saturating_add(w));
        } else {
            runtime.reset_engine();
            self.next_poll_ms = None;
            self.engine_dirty = false;
        }

        changed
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
                if let Some(q) = self.queries[idx].as_mut() {
                    q.set_state(QueryState::Failure);
                }
                changed = true;
            }
            idx += 1;
        }
        changed
    }

    fn fail_all_pending(&mut self) -> bool {
        let mut changed = false;
        let mut i = 0;
        while i < self.queries.len() {
            if matches!(
                self.queries[i],
                Some(DnsQuery {
                    state: QueryState::Pending(_),
                    ..
                })
            ) {
                if let Some(q) = self.queries[i].as_mut() {
                    q.set_state(QueryState::Failure);
                }
                changed = true;
            }
            i += 1;
        }
        changed
    }

    #[inline(never)]
    fn ensure_engine(
        &mut self,
        runtime: &mut DnsRuntime,
        sources: [EngineEndpoint; MAX_SOURCES],
        unicast: [EngineAddress; MAX_SOURCES],
        source_count: usize,
        now_ms: u64,
    ) -> bool {
        let sources_changed = !same_sources(
            &runtime.sources,
            runtime.source_count,
            &sources,
            source_count,
        );
        if runtime.engine.is_none() || sources_changed {
            let cfg = build_engine_config(sources, unicast, source_count);
            runtime.engine = Dns::new(cfg);
            if runtime.engine.is_none() {
                return false;
            }
            runtime.epoch_ms = now_ms;
            runtime.sources = sources;
            runtime.source_count = source_count;
            self.engine_dirty = false;
            let mut i = 0;
            while i < self.queries.len() {
                if let Some(DnsQuery {
                    state: QueryState::Pending(pq),
                    ..
                }) = &mut self.queries[i]
                {
                    pq.submitted = false;
                }
                i += 1;
            }
        }
        runtime.engine.is_some()
    }

    fn sync_clock_and_submit(&mut self, runtime: &mut DnsRuntime, now_ms: u64) {
        let Some(engine) = runtime.engine.as_mut() else {
            return;
        };
        let target_now = now_ms.saturating_sub(runtime.epoch_ms);
        if target_now > engine.now() {
            let elapsed = target_now - engine.now();
            let _ = engine.step(EngineInput::Tick {
                elapsed_ms: elapsed,
            });
        }
        let mut i = 0;
        while i < self.queries.len() {
            let to_submit = match &self.queries[i] {
                Some(DnsQuery {
                    state: QueryState::Pending(pq),
                    ..
                }) if !pq.submitted => Some(*pq),
                _ => None,
            };
            if let Some(pq) = to_submit {
                let deadline = pq.deadline_ms.saturating_sub(runtime.epoch_ms);
                let lookup = EngineLookup {
                    handle: pq.engine_handle,
                    question: EngineQuestion {
                        name: pq.name,
                        qtype: pq.qtype.to_u16(),
                        qclass: CLASS_IN,
                    },
                    servers: pq.servers,
                    server_count: pq.server_count,
                    deadline,
                    tcp_first: false,
                    edns: EdnsMode::Optional,
                };
                if !matches!(
                    engine.step(EngineInput::Lookup(lookup)),
                    Some(EngineOutput::Failed { .. })
                ) && let Some(DnsQuery {
                    state: QueryState::Pending(slot_pq),
                    ..
                }) = &mut self.queries[i]
                {
                    slot_pq.submitted = true;
                }
            }
            i += 1;
        }
    }

    fn service_engine(&mut self, runtime: &mut DnsRuntime, cx: &mut Context) -> bool {
        let Some(engine) = runtime.engine.as_mut() else {
            return false;
        };
        let mut changed = false;
        let mut steps = 0;
        while steps < MAX_LOOKUPS * 4 {
            steps += 1;
            let mut drained_any = false;
            while let Some(out) = engine.step(EngineInput::Drain) {
                drained_any = true;
                changed |=
                    self.handle_engine_output(&mut runtime.scratch, &mut runtime.tx_queue, &out);
            }
            if !matches!(engine.wake(), Some(w) if w <= engine.now()) {
                break;
            }
            let draw = cx.rand_u32();
            let id = (draw & 0xffff) as u16;
            // RFC 5452 section 9.2: ephemeral ports in 1024..=65535.
            let port = 1024u16.wrapping_add(((draw >> 16) as u16) % 64512u16);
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

    fn handle_engine_output(
        &mut self,
        scratch: &mut Scratch,
        tx_queue: &mut DnsTxQueue,
        out: &EngineOutput<PacketBuf>,
    ) -> bool {
        match out {
            EngineOutput::Query {
                route: EngineRoute::Udp { local, remote },
                id,
                question,
                opt,
            } => {
                if self.record_outgoing(question, local.port, *id).is_none() {
                    return false;
                }
                let mut wire_buf = [0u8; MAX_DNS_QUERY_WIRE];
                let Some(len) = encode_query(scratch, *id, question, *opt, &mut wire_buf) else {
                    return false;
                };
                tx_queue.push(
                    ip_from_engine(local),
                    local.port,
                    ip_from_engine(remote),
                    remote.port,
                    self.hop_limit,
                    &wire_buf[..len],
                )
            }
            EngineOutput::Failed { handle, .. } => self.fail_by_handle(*handle),
            EngineOutput::Query {
                route: EngineRoute::Tcp { .. },
                ..
            }
            | EngineOutput::Connect { .. }
            | EngineOutput::Close { .. }
            | EngineOutput::Respond { .. } => false,
        }
    }

    fn record_outgoing(
        &mut self,
        question: &EngineQuestion,
        local_port: u16,
        txid: u16,
    ) -> Option<usize> {
        // Prefer a pending query matching this question that has not yet sent,
        // otherwise any matching pending query (for retransmissions).
        let mut fallback = None;
        let mut i = 0;
        while i < self.queries.len() {
            if let Some(DnsQuery {
                state: QueryState::Pending(pq),
                ..
            }) = &mut self.queries[i]
                && pq.qtype.to_u16() == question.qtype
                && pq.name.bytes() == question.name.bytes()
            {
                if pq.sent_count == 0 {
                    pq.record_attempt(local_port, txid);
                    return Some(i);
                }
                if fallback.is_none() {
                    fallback = Some(i);
                }
            }
            i += 1;
        }
        if let Some(idx) = fallback
            && let Some(DnsQuery {
                state: QueryState::Pending(pq),
                ..
            }) = &mut self.queries[idx]
        {
            pq.record_attempt(local_port, txid);
            return Some(idx);
        }
        None
    }

    fn fail_by_handle(&mut self, handle: u64) -> bool {
        let mut i = 0;
        while i < self.queries.len() {
            let matches = matches!(
                self.queries[i],
                Some(DnsQuery {
                    state: QueryState::Pending(pq),
                    ..
                }) if pq.engine_handle == handle
            );
            if matches {
                if let Some(q) = self.queries[i].as_mut() {
                    q.set_state(QueryState::Failure);
                }
                return true;
            }
            i += 1;
        }
        false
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
fn decode_reply(
    parser: &mut ReadMessage,
    payload: &[u8],
) -> Option<EngineMessage<PacketBuf, MAX_RECORDS>> {
    if payload.len() < 12 || payload.len() > UDP_RECEIVE_SIZE as usize {
        return None;
    }
    let octets = PacketBuf::from_slice(payload)?;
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
    msg: &mut EngineMessage<PacketBuf, MAX_RECORDS>,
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

/// Encodes an outgoing standard DNS query with `fictionet_proto_dns::dns_message::Message::emitter`.
fn encode_query(
    scratch: &mut Scratch,
    id: u16,
    question: &EngineQuestion,
    opt: Option<u16>,
    out: &mut [u8],
) -> Option<usize> {
    let qbytes = question.name.bytes();
    let qlen = qbytes.len();
    if qlen == 0 || qlen > DNS_MAX_NAME_SIZE || qbytes[qlen - 1] != 0 {
        return None;
    }

    let proto_q = [ProtoQuestion {
        name: ProtoName {
            wire: Span {
                start: 0,
                end: qlen,
            },
        },
        kind: question.qtype,
        class: question.qclass,
    }];
    let opt_rr = [ProtoRecord {
        name: ProtoName {
            wire: Span {
                start: qlen - 1,
                end: qlen,
            },
        },
        kind: TYPE_OPT,
        class: opt.unwrap_or(512),
        ttl: 0,
        data: Span::EMPTY,
    }];
    let additionals: &[ProtoRecord] = if opt.is_some() { &opt_rr } else { &[] };

    let msg = ProtoMessage {
        id,
        flags: FLAGS_RD,
        questions: &proto_q,
        answers: &[],
        authorities: &[],
        additionals,
    };
    let mut emitter = msg.emitter(qbytes, scratch).ok()?;
    let (written, done) = emitter.emit(out);
    if done { Some(written) } else { None }
}

/// Extracts matching A / AAAA addresses from a verified decoded reply,
/// following in-packet CNAME aliases up to [`MAX_CNAME_HOPS`].
fn extract_addresses(
    msg: &EngineMessage<PacketBuf, MAX_RECORDS>,
    payload: &[u8],
    start_name: EngineName,
    qtype: DnsQueryType,
) -> QueryResult {
    let mut target = start_name;
    let mut result = QueryResult::new();
    let answer_count = (msg.answers as usize).min(MAX_RECORDS);

    // First resolve any in-packet CNAME chain cleanly (even if out of order).
    let mut hops = 0;
    while hops < MAX_CNAME_HOPS {
        let mut followed = false;
        let mut i = 0;
        while i < answer_count {
            let rec = msg.records[i];
            if rec.class == CLASS_IN
                && rec.kind == DnsQueryType::Cname.to_u16()
                && msg.name_is(rec.name_at as usize, &target)
                && let Some(next_name) =
                    expand_wire_name(payload, rec.data_start as usize, rec.data_end as usize)
            {
                target = next_name;
                followed = true;
                break;
            }
            i += 1;
        }
        if !followed {
            break;
        }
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

    result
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

const fn engine_endpoint(addr: IpAddress, port: u16) -> EngineEndpoint {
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

const fn engine_address(addr: IpAddress) -> EngineAddress {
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

const fn ip_from_engine(ep: &EngineEndpoint) -> IpAddress {
    if ep.wide {
        IpAddress::Ipv6(Ipv6Address::from_octets(ep.addr))
    } else {
        IpAddress::Ipv4(Ipv4Address::new(
            ep.addr[0], ep.addr[1], ep.addr[2], ep.addr[3],
        ))
    }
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
        listeners: [EngineEndpoint::ZERO; MAX_SOURCES],
        listener_count: 0,
        unicast,
        unicast_count: source_count,
        server_hold_ms: 5000,
        held_max: 1,
    }
}
