//! Decoding packets the way Wireshark shows them: a list line (source,
//! destination, protocol, info) and a tree of layers whose fields point at
//! their bytes.
//!
//! Packets on a link are raw IPv4 or IPv6, with no Ethernet header. A
//! [`Dissector`](fictionet::stdlib::dissect::Dissector) sees every copied packet of one link in order, so it can
//! follow TCP streams across packets.

mod app;
#[cfg(test)]
mod capture_tests;
mod conversation;
/// Copyable HTTP/2 and gRPC presentation.
pub mod http2;
mod json;
mod present;
/// Copyable capture decoders and presenters for the built-in protocols.
pub mod protocols;
mod registry;
/// Copyable TLS record presentation, handshake state, and decryption.
pub mod tls;
mod transport;

pub use conversation::{Conversation, SelectionState};
#[cfg(feature = "explore")]
pub use present::StreamMutation;
pub use present::{Observed, ObservedSnapshot, PacketPlacement, Place, Placement, Present};
pub use registry::{Context, Match, Pair, PairSnapshot, Protocol, Registry, Selection};
use transport::{IcmpMessage, TcpHeader, UdpHeader, endpoint};

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Write};
use std::net::{IpAddr, SocketAddr};
use std::num::NonZeroUsize;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use fictionet::stdlib::codec::{be16, be32};
use fictionet::stdlib::layer::{
    Admit, Budget, Child, ChildId, Chunk, Direction, Driver, MuxEvent, ObservedEvent, PacketEvent,
    ScopeSource, Termination,
};
use fictionet::stdlib::network::ip::Header;
use fictionet::stdlib::network::observer::{self, Observer, ObserverReport};
use fictionet::stdlib::network::packet::{Capture, Ingress, ObservedIpPacket, Scope};
use fictionet::sync::Mutex;
use fictionet::time::Instant;
use fictionet::{Seed, Stream};

/// One line of an `SSLKEYLOGFILE`: a TLS secret and the client random it
/// belongs to. Debug output excludes the secret.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct KeyLine {
    /// SSLKEYLOGFILE label, such as CLIENT_TRAFFIC_SECRET_0.
    pub label: String,
    /// ClientHello random identifying the session.
    pub client_random: Vec<u8>,
    /// Traffic secret bytes.
    pub secret: Vec<u8>,
}

impl fmt::Debug for KeyLine {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("KeyLine")
            .field("label", &self.label)
            .field("client_random", &self.client_random)
            .field("secret_len", &self.secret.len())
            .finish()
    }
}

/// Pending TLS secrets indexed by client random. Clones share a bounded
/// store, with a default limit of 4,096 lines. A session owns its derived
/// decryption keys; once a record authenticates, it removes only the exact
/// source lines it authenticated. Admission evicts the oldest unclaimed line
/// first. A ClientHello registers a live session until both directions end
/// or the session drops. If every held line belongs to a live session,
/// eviction reports that loss in the affected sessions' next decoded input
/// or end, through [`Decoded::tls_key_losses`].
#[derive(Clone)]
pub struct KeyLog {
    shared: Arc<Lines>,
}

struct Lines {
    held: Mutex<KeyLines>,
    revision: AtomicUsize,
    limit: NonZeroUsize,
}

#[derive(Default)]
struct KeyLines {
    sessions: BTreeMap<Vec<u8>, Vec<Arc<KeyEntry>>>,
    ordered: BTreeMap<usize, Arc<KeyEntry>>,
    unclaimed: BTreeSet<usize>,
    live: BTreeMap<Vec<u8>, BTreeMap<TlsSessionId, Arc<AtomicUsize>>>,
    next_session: usize,
}

struct KeyEntry {
    line: KeyLine,
    order: usize,
}

/// Identity of a TLS session within one shared key log, including tunnels.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TlsSessionId(usize);

/// Pending secrets lost while a session could still authenticate them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TlsKeyLoss {
    /// The session whose ClientHello registered interest in these secrets.
    pub session: TlsSessionId,
    /// The random supplied by that session's ClientHello.
    pub client_random: Vec<u8>,
    /// Lines evicted since this session's previous decoded input or end.
    pub lines: usize,
}

/// Owned by the parsed session, independently of whether keys arrived yet.
struct LiveKeys {
    log: KeyLog,
    random: Vec<u8>,
    session: TlsSessionId,
    lost: Arc<AtomicUsize>,
}

impl LiveKeys {
    fn end(self, decoded: &mut Decoded) {
        self.detach();
        self.report(decoded);
    }

    fn detach(&self) {
        let mut held = self.log.shared.held.lock();
        let Some(sessions) = held.live.get_mut(&self.random) else {
            return;
        };
        sessions.remove(&self.session);
        if sessions.is_empty() {
            held.live.remove(&self.random);
            let KeyLines {
                sessions,
                unclaimed,
                ..
            } = &mut *held;
            if let Some(lines) = sessions.get(&self.random) {
                unclaimed.extend(lines.iter().map(|line| line.order));
            }
        }
    }

    fn report(&self, decoded: &mut Decoded) {
        let lines = self.lost.swap(0, Ordering::AcqRel);
        if lines != 0 {
            decoded.tls_key_losses.push(TlsKeyLoss {
                session: self.session,
                client_random: self.random.clone(),
                lines,
            });
        }
    }
}

impl Drop for LiveKeys {
    fn drop(&mut self) {
        self.detach();
    }
}

impl KeyLines {
    fn remove(&mut self, order: usize) {
        let Some(entry) = self.ordered.remove(&order) else {
            return;
        };
        self.unclaimed.remove(&order);
        let random = &entry.line.client_random;
        let lines = self.sessions.get_mut(random).unwrap();
        lines.retain(|line| line.order != order);
        if lines.is_empty() {
            self.sessions.remove(random);
        }
    }
}

/// The last mutation a reader saw, including retirement and eviction.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Seen(usize);

impl Default for KeyLog {
    fn default() -> Self {
        Self::new(NonZeroUsize::new(4096).unwrap())
    }
}

impl KeyLog {
    /// Copies the pending lines, their indexes, and live loss counters.
    /// Shared owners must include this state once in their exploration key.
    #[doc(hidden)]
    pub fn snapshot(&self) -> KeyLogSnapshot {
        let held = self.shared.held.lock();
        KeyLogSnapshot {
            revision: self.shared.revision.load(Ordering::Acquire),
            limit: self.shared.limit,
            sessions: held
                .sessions
                .iter()
                .map(|(random, entries)| PendingSnapshot {
                    random: random.clone(),
                    entries: entries
                        .iter()
                        .map(|entry| (entry.order, entry.line.clone()))
                        .collect(),
                })
                .collect(),
            ordered: held
                .ordered
                .iter()
                .map(|(order, entry)| (*order, entry.line.clone()))
                .collect(),
            unclaimed: held.unclaimed.iter().copied().collect(),
            live: held
                .live
                .iter()
                .map(|(random, sessions)| LiveSnapshot {
                    random: random.clone(),
                    sessions: sessions
                        .iter()
                        .map(|(id, lost)| (*id, lost.load(Ordering::Acquire)))
                        .collect(),
                })
                .collect(),
            next_session: held.next_session,
        }
    }

    /// Holds at most `max_lines` pending lines. A nonzero capacity always
    /// admits new lines, preferring the oldest unclaimed ones. If all
    /// held lines are live, the oldest is evicted and each affected
    /// session receives a typed loss. Derived keys survive eviction.
    pub fn new(max_lines: NonZeroUsize) -> Self {
        Self {
            shared: Arc::new(Lines {
                held: Mutex::new(KeyLines::default()),
                revision: AtomicUsize::new(0),
                limit: max_lines,
            }),
        }
    }

    /// Adds every line, evicting the oldest unclaimed line as needed.
    /// Ordered indexes select the oldest line without scanning randoms.
    /// Late lines from ended sessions have the same bounded lifetime.
    pub fn extend(&self, lines: impl IntoIterator<Item = KeyLine>) {
        let mut held = self.shared.held.lock();
        for line in lines {
            if held.ordered.len() == self.shared.limit.get() {
                let order = held
                    .unclaimed
                    .first()
                    .copied()
                    .unwrap_or_else(|| *held.ordered.first_key_value().unwrap().0);
                let entry = &held.ordered[&order];
                if let Some(sessions) = held.live.get(&entry.line.client_random) {
                    for lost in sessions.values() {
                        lost.fetch_add(1, Ordering::Release);
                    }
                }
                held.remove(order);
            }
            let order = self.shared.revision.fetch_add(1, Ordering::Release);
            if !held.live.contains_key(&line.client_random) {
                held.unclaimed.insert(order);
            }
            let entry = Arc::new(KeyEntry { line, order });
            held.sessions
                .entry(entry.line.client_random.clone())
                .or_default()
                .push(entry.clone());
            held.ordered.insert(order, entry);
        }
    }

    fn register(&self, random: &[u8]) -> LiveKeys {
        let mut held = self.shared.held.lock();
        let session = TlsSessionId(held.next_session);
        held.next_session = held
            .next_session
            .checked_add(1)
            .expect("TLS session identity exhausted");
        let lost = Arc::new(AtomicUsize::new(0));
        held.live
            .entry(random.to_vec())
            .or_default()
            .insert(session, lost.clone());
        let KeyLines {
            sessions,
            unclaimed,
            ..
        } = &mut *held;
        if let Some(lines) = sessions.get(random) {
            for line in lines {
                unclaimed.remove(&line.order);
            }
        }
        LiveKeys {
            log: self.clone(),
            random: random.to_vec(),
            session,
            lost,
        }
    }

    /// Authentication, not a peer's claimed random, authorizes retirement.
    fn retire(&self, entry: &KeyEntry) {
        let mut held = self.shared.held.lock();
        held.remove(entry.order);
        self.shared.revision.fetch_add(1, Ordering::Release);
    }

    /// Reads only this client's pending lines when the shared log changed.
    fn read_new<T>(
        &self,
        client_random: &[u8],
        seen: &mut Seen,
        read: impl FnOnce(&[Arc<KeyEntry>]) -> T,
    ) -> Option<T> {
        if self.shared.revision.load(Ordering::Acquire) == seen.0 {
            return None;
        }
        let held = self.shared.held.lock();
        *seen = Seen(self.shared.revision.load(Ordering::Acquire));
        Some(read(
            held.sessions.get(client_random).map_or(&[], Vec::as_slice),
        ))
    }
}

/// A lossless value snapshot of a shared TLS key log. Debug omits secrets.
#[doc(hidden)]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct KeyLogSnapshot {
    revision: usize,
    limit: NonZeroUsize,
    sessions: Vec<PendingSnapshot>,
    ordered: Vec<(usize, KeyLine)>,
    unclaimed: Vec<usize>,
    live: Vec<LiveSnapshot>,
    next_session: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct PendingSnapshot {
    random: Vec<u8>,
    entries: Vec<(usize, KeyLine)>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct LiveSnapshot {
    random: Vec<u8>,
    sessions: Vec<(TlsSessionId, usize)>,
}

impl fmt::Debug for KeyLog {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let held = self.shared.held.lock();
        f.debug_struct("KeyLog")
            .field("lines", &held.ordered.len())
            .field("limit", &self.shared.limit)
            .finish()
    }
}

/// Renders bytes as lowercase hexadecimal, with two digits per byte.
pub fn hex(b: &[u8]) -> String {
    let mut s = String::with_capacity(b.len() * 2);
    push_hex(&mut s, b);
    s
}

/// A field of a layer, and where its bytes are.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field {
    /// Display name.
    pub name: String,
    /// Display value.
    pub value: String,
    /// Byte range in the layer's buffer.
    pub range: Option<(usize, usize)>,
}

/// One protocol layer of a packet.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layer {
    /// Display name.
    pub name: String,
    /// One-line description.
    pub summary: String,
    /// Which buffer the ranges index: 0 is the packet itself.
    pub buf: usize,
    /// Byte range in the selected buffer.
    pub range: (usize, usize),
    /// Fields and notes in display order.
    pub fields: Vec<Field>,
}

impl Layer {
    /// Creates an empty layer with the given buffer and byte range.
    pub fn new(name: &str, buf: usize, range: (usize, usize)) -> Layer {
        Layer {
            name: name.to_owned(),
            summary: String::new(),
            buf,
            range,
            fields: Vec::new(),
        }
    }

    /// Adds a field with a byte range in this layer's buffer.
    pub fn field(&mut self, name: &str, value: impl Into<String>, range: (usize, usize)) {
        self.fields.push(Field {
            name: name.to_owned(),
            value: value.into(),
            range: Some(range),
        });
    }

    /// Adds a note without a byte range.
    pub fn note(&mut self, name: &str, value: impl Into<String>) {
        self.fields.push(Field {
            name: name.to_owned(),
            value: value.into(),
            range: None,
        });
    }

    /// Roughly how many bytes the layer adds to the packet's detail.
    fn size(&self) -> usize {
        let fields = self.fields.iter().fold(0usize, |sum, f| {
            sum.saturating_add(f.name.len())
                .saturating_add(f.value.len())
                .saturating_add(32)
        });
        self.name
            .len()
            .saturating_add(self.summary.len())
            .saturating_add(fields)
            .saturating_add(64)
    }
}

/// The most bytes of layers and buffers one packet's detail holds. One
/// packet can complete many messages at once, such as when it fills a gap
/// that held segments were waiting on, and HTTP/2 headers can name the
/// same long table entry many times over. Past this, the decoders still
/// follow the stream, but what they find is not kept.
pub(crate) const MAX_DETAIL: usize = 1 << 20;
/// The longest list line kept.
const MAX_INFO: usize = 1024;

/// Ordering of summaries within one protocol level.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum SummaryPriority {
    /// A summary appended in arrival order.
    #[default]
    Normal,
    /// A primary message that leads accompanying control information.
    Primary,
}

/// A decoded packet.
#[derive(Debug, Default)]
pub struct Decoded {
    /// The capture association supplied with this observation.
    pub ingress: Option<Ingress>,
    /// This observation's number in the dissector's input order. Together
    /// with `ingress`, records associate local source numbers with the
    /// original capture, whose packet numbers may repeat across points.
    pub observation: Option<u64>,
    /// Source endpoint.
    pub src: String,
    /// Destination endpoint.
    pub dst: String,
    /// Highest decoded protocol.
    pub proto: String,
    /// Packet list summary.
    pub info: String,
    /// Pending key lines evicted while their TLS sessions were live.
    /// Each session drains its losses on its next input or end; nested
    /// sessions have distinct identities even when their randoms match.
    pub tls_key_losses: Vec<TlsKeyLoss>,
    /// Packet annotations.
    pub tags: Vec<&'static str>,
    /// How high the protocol in `proto` is: 0 for IP and transport, 1 for
    /// TLS, 2 for what TLS carries and other applications.
    pub(crate) level: u8,
    summary_priority: SummaryPriority,
    /// Protocol layers in display order.
    pub layers: Vec<Layer>,
    /// Bytes other than the packet that layers point into, such as
    /// decrypted TLS, with a name for each.
    pub extra: Vec<(String, Vec<u8>)>,
    /// Bytes of layers and buffers kept so far, toward [`MAX_DETAIL`].
    used: usize,
    /// Layers and buffers not kept, past [`MAX_DETAIL`].
    pub(crate) cut: usize,
}

impl Decoded {
    /// Updates the packet summary at an application level: 1 for TLS,
    /// 2 for its payload or another application protocol.
    pub fn application(&mut self, level: u8, protocol: &str, text: &str) {
        self.application_with_priority(level, protocol, text, SummaryPriority::Normal);
    }

    /// Updates the summary, putting a higher-priority message before existing
    /// summaries at the same protocol level. Equal priorities retain arrival order.
    pub fn application_with_priority(
        &mut self,
        level: u8,
        protocol: &str,
        text: &str,
        priority: SummaryPriority,
    ) {
        if level > self.level {
            self.level = level;
            self.summary_priority = priority;
            self.proto = protocol.into();
            self.info = text.to_owned();
        } else if level == self.level {
            if priority > self.summary_priority {
                self.info = format!("{text}, {}", self.info);
                self.summary_priority = priority;
            } else {
                self.info.push_str(", ");
                self.info.push_str(text);
            }
        }
        self.cap_info();
    }

    /// The summary priority: 0 for transport, 1 for TLS, 2 for applications.
    pub fn level(&self) -> u8 {
        self.level
    }

    /// The layers as a JSON array.
    pub fn layers_json(&self) -> String {
        let mut out = String::new();
        self.write_layers(&mut out);
        out
    }

    /// Appends the layers as a JSON array: objects with `name`, `summary`,
    /// `buf`, `range` and `fields`, each field with `name`, `value` and,
    /// if it points at bytes, `range`. Written straight into `out`, since
    /// this runs for every packet kept on a watched link.
    pub fn write_layers(&self, out: &mut String) {
        out.push('[');
        for (i, l) in self.layers.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"name\":");
            json::string(out, &l.name);
            out.push_str(",\"summary\":");
            json::string(out, &l.summary);
            #[expect(
                clippy::let_underscore_must_use,
                reason = "fmt::Write for String never returns Err"
            )]
            let _ = write!(
                out,
                ",\"buf\":{},\"range\":[{},{}],\"fields\":[",
                l.buf, l.range.0, l.range.1
            );
            for (j, f) in l.fields.iter().enumerate() {
                if j > 0 {
                    out.push(',');
                }
                out.push_str("{\"name\":");
                json::string(out, &f.name);
                out.push_str(",\"value\":");
                json::string(out, &f.value);
                if let Some((a, b)) = f.range {
                    #[expect(
                        clippy::let_underscore_must_use,
                        reason = "fmt::Write for String never returns Err"
                    )]
                    let _ = write!(out, ",\"range\":[{a},{b}]");
                }
                out.push('}');
            }
            out.push_str("]}");
        }
        out.push(']');
    }

    /// Appends the buffers as a JSON array: the packet, then each extra
    /// buffer, as objects with `name` and `hex`.
    pub fn write_buffers(&self, out: &mut String, packet: &[u8]) {
        out.reserve(
            2 * packet.len()
                + self
                    .extra
                    .iter()
                    .map(|(n, b)| n.len() + 2 * b.len() + 24)
                    .sum::<usize>()
                + 32,
        );
        out.push('[');
        let all = std::iter::once(("Packet", packet))
            .chain(self.extra.iter().map(|(n, b)| (n.as_str(), b.as_slice())));
        for (i, (name, bytes)) in all.enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"name\":");
            json::string(out, name);
            out.push_str(",\"hex\":\"");
            push_hex(out, bytes);
            out.push_str("\"}");
        }
        out.push(']');
    }

    /// Adds a buffer and returns its index. Past the 1 MiB detail limit, the buffer
    /// is not kept, and neither is any layer after it, so the index it
    /// returns is never shown.
    pub fn buffer(&mut self, name: &str, bytes: Vec<u8>) -> usize {
        // Shown as hex: two characters a byte.
        if !self.take(name.len().saturating_add(bytes.len().saturating_mul(2))) {
            return self.extra.len() + 1;
        }
        self.extra.push((name.to_owned(), bytes));
        self.extra.len()
    }

    /// Adds a layer, unless the detail is full.
    pub fn push(&mut self, layer: Layer) {
        if self.take(layer.size()) {
            self.layers.push(layer);
        }
    }

    /// Adds a note to the layer at `layer`, unless the detail is full or
    /// that layer was not kept.
    fn note(&mut self, layer: usize, name: &str, value: String) {
        let size = name.len().saturating_add(value.len()).saturating_add(32);
        if layer < self.layers.len() && self.take(size) {
            self.layers[layer].note(name, value);
        }
    }

    /// Counts `n` more bytes toward [`MAX_DETAIL`], if they fit and nothing
    /// was cut before.
    fn take(&mut self, n: usize) -> bool {
        if self.cut > 0 || n > self.room() {
            self.cut = self.cut.saturating_add(1);
            return false;
        }
        self.used += n;
        true
    }

    /// Bytes the detail still has room for.
    pub fn room(&self) -> usize {
        if self.cut > 0 {
            0
        } else {
            MAX_DETAIL - self.used
        }
    }

    /// Adds a tag, once.
    pub fn tag(&mut self, tag: &'static str) {
        if !self.tags.contains(&tag) {
            self.tags.push(tag);
        }
    }

    /// Keeps at most 1,024 bytes of the list line, then adds an ellipsis
    /// if it was shortened. The cut preserves UTF-8 character boundaries.
    pub fn cap_info(&mut self) {
        if self.info.len() > MAX_INFO {
            let mut end = MAX_INFO;
            while !self.info.is_char_boundary(end) {
                end -= 1;
            }
            self.info.truncate(end);
            self.info.push('…');
        }
    }
}

/// Decodes the packets of one link, in order.
///
/// TCP goes through a passive [`Observer`], which puts each connection
/// back in order and says where bytes are missing and how each direction
/// ended; the dissector decodes what each connection carries. UDP
/// datagrams between the same two endpoints are one conversation, kept
/// across datagrams, for at most 256 conversations at once; past that, the
/// one seen longest ago is forgotten.
pub struct Dissector {
    child_scopes: ScopeSource,
    world: fictionet::stdlib::layer::LayerWorld,
    observer: Driver<Observer>,
    connections: BTreeMap<ChildId, Watched>,
    udp: BTreeMap<(Scope, SocketAddr, SocketAddr), Datagrams>,
    registry: Registry,
    keys: KeyLog,
    /// Packets decoded so far: the number of the last one.
    packets: u64,
}

/// UDP conversations kept at once.
const UDP_CONVERSATIONS: usize = 256;

/// One TCP connection the observer follows.
struct Watched {
    /// The observer's handle, held while the connection lasts.
    _child: Child,
    /// The ports, the lower endpoint's first.
    ports: (u16, u16),
    /// The observer's endpoints: its forward direction runs from the first
    /// to the second.
    endpoints: (SocketAddr, SocketAddr),
    /// Whether the observer's forward direction, from the endpoint it saw
    /// first, runs from the higher endpoint to the lower.
    flip: bool,
    /// The decoders, from the first byte or gap on.
    conversation: Option<Conversation>,
    /// Bytes delivered each way.
    delivered: [u64; 2],
}

/// One UDP conversation: datagrams between two endpoints, both ways.
struct Datagrams {
    /// The sender of the first datagram.
    first: SocketAddr,
    /// The ports, the first sender's first.
    ports: (u16, u16),
    protocol: Option<Box<dyn Protocol>>,
    /// The number of the packet that last carried a datagram of it.
    last: u64,
}

/// A TCP observer within `limits`, driven with no clock or entropy of its
/// own: an observer reads neither.
fn tcp_observer(child_scopes: &ScopeSource, limits: observer::Limits) -> Driver<Observer> {
    Driver::new(
        Observer::new(child_scopes, limits),
        Stream::new(Seed::from_u64(0)),
        Budget::unlimited(),
        Instant::ZERO,
    )
}

impl Default for Dissector {
    fn default() -> Dissector {
        let child_scopes = ScopeSource::default();
        Dissector {
            world: fictionet::stdlib::layer::LayerWorld::new(64 << 20),
            observer: tcp_observer(&child_scopes, observer::Limits::default()),
            child_scopes,
            connections: BTreeMap::new(),
            udp: BTreeMap::new(),
            registry: Registry::default(),
            keys: KeyLog::default(),
            packets: 0,
        }
    }
}

impl std::fmt::Debug for Dissector {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Dissector")
            .field("registry", &self.registry)
            .finish_non_exhaustive()
    }
}

fn ip_proto_name(p: u8) -> &'static str {
    match p {
        1 => "ICMP",
        6 => "TCP",
        17 => "UDP",
        58 => "ICMPv6",
        _ => "IP",
    }
}

#[derive(Clone, Copy)]
struct DecodeContext<'a> {
    protocol: Option<&'a str>,
    complete: bool,
    ingress: Ingress,
}

impl Dissector {
    /// Creates a dissector with built-in or user protocol registrations,
    /// and an empty key log of its own.
    pub fn with_registry(registry: Registry) -> Self {
        Self {
            registry,
            ..Self::default()
        }
    }

    /// The capture's TLS secrets. Lines added to it reach sessions already
    /// open, at their next encrypted record.
    pub fn keys(&self) -> &KeyLog {
        &self.keys
    }

    /// Forgets every connection after packets were missed, such as when a
    /// capture sampled or evicted some. No decoder joins bytes across the
    /// gap. Reassembly limits, the registry and pending key lines stay as
    /// they are; session-owned decryption keys are dropped, and pending
    /// lines from those sessions become unclaimed.
    pub fn lost(&mut self) {
        self.world
            .enter(self.observer.now(), |room| self.observer.cancel(room));
        self.observer = tcp_observer(&self.child_scopes, self.observer.layer().limits());
        self.connections.clear();
        self.udp.clear();
    }

    /// Finishes the capture. Each TCP direction still open ends: what was
    /// held past a hole is decoded after its gap, and the direction ends
    /// as incomplete, since a capture ending without a FIN does not show
    /// that the sender finished. Returns what that completes, as one more
    /// entry, whose first layer notes how each stream ended and what was
    /// missing. The dissector then starts over, as for a new capture.
    pub fn finish(&mut self) -> Decoded {
        let mut d = Decoded {
            info: "End of capture".into(),
            ..Decoded::default()
        };
        let mut end = Layer::new("End of capture", 0, (0, 0));
        end.summary = format!("{} TCP connections were open", self.connections.len());
        d.push(end);
        let (_, seen) = self.observe(PacketEvent::Ended);
        self.apply(seen, &mut d, None, 0, None);
        self.lost();
        d.cap_info();
        d
    }

    /// Decodes one raw IPv4 or IPv6 packet. TLS is decrypted with the
    /// lines in [`keys`](Self::keys). Packet sources may be pcap readers or
    /// live captures.
    pub fn decode(&mut self, p: &[u8]) -> Decoded {
        self.decode_with(p, None, true)
    }

    /// Decodes an unlabelled copy with its service identity and payload
    /// availability. Use [`Self::decode_captured`] for capture provenance.
    pub fn decode_with(&mut self, p: &[u8], protocol: Option<&str>, complete: bool) -> Decoded {
        let mut decoded = self.decode_captured(p, protocol, complete, Ingress::default());
        decoded.ingress = None;
        decoded
    }

    /// Decodes an observation in its network and capture point. The caller
    /// retains these identities across replacement tunnels and replay.
    pub fn decode_captured(
        &mut self,
        p: &[u8],
        protocol: Option<&str>,
        complete: bool,
        ingress: Ingress,
    ) -> Decoded {
        self.packets += 1;
        let context = DecodeContext {
            protocol,
            complete: complete && ingress.capture.is_none_or(|c| c.original_len <= p.len()),
            ingress,
        };
        let mut d = Decoded {
            ingress: Some(ingress),
            observation: Some(self.packets),
            ..Decoded::default()
        };
        match p.first().map(|b| b >> 4) {
            Some(4) => self.ipv4(p, &mut d, context),
            Some(6) => self.ipv6(p, &mut d, context),
            _ => {
                d.proto = "?".into();
                d.info = format!("Not an IP packet ({} bytes)", p.len());
                d.tag("malformed");
            }
        }
        if d.cut > 0 {
            let mut l = Layer::new("Not shown", 0, (0, 0));
            l.summary = format!(
                "{} more layers and buffers: one packet's detail holds at most 1 MiB",
                d.cut
            );
            d.layers.push(l);
        }
        d.cap_info();
        d
    }

    fn ipv4(&mut self, p: &[u8], d: &mut Decoded, mut context: DecodeContext<'_>) {
        let Some(header) = Header::parse_truncated(p) else {
            return truncated(d, "IPv4", p.len());
        };
        let ihl = header.payload.start;
        let total = usize::from(u16::from_be_bytes([p[2], p[3]]));
        context.complete &= total <= p.len();
        let (src, dst, proto) = (header.src, header.dst, header.protocol);
        let flags = p[6] >> 5;
        let offset = header.fragment.map_or(0, |fragment| fragment.offset);
        let mut l = Layer::new("Internet Protocol Version 4", 0, (0, ihl));
        l.summary = format!("Src: {src}, Dst: {dst}");
        l.field("Version", "4", (0, 1));
        l.field("Header length", format!("{ihl} bytes"), (0, 1));
        l.field("Differentiated services", format!("0x{:02x}", p[1]), (1, 2));
        l.field("Total length", total.to_string(), (2, 4));
        let Some(identification) = be16(p, 4) else {
            return truncated(d, "IPv4", p.len());
        };
        l.field(
            "Identification",
            format!("0x{:04x} ({})", identification, identification),
            (4, 6),
        );
        let mut fl = Vec::new();
        if flags & 2 != 0 {
            fl.push("Don't fragment");
        }
        if flags & 1 != 0 {
            fl.push("More fragments");
        }
        l.field(
            "Flags",
            if fl.is_empty() {
                "none".to_owned()
            } else {
                fl.join(", ")
            },
            (6, 7),
        );
        l.field("Fragment offset", offset.to_string(), (6, 8));
        l.field("Time to live", p[8].to_string(), (8, 9));
        l.field(
            "Protocol",
            format!("{} ({proto})", ip_proto_name(proto)),
            (9, 10),
        );
        let Some(checksum) = be16(p, 10) else {
            return truncated(d, "IPv4", p.len());
        };
        l.field("Header checksum", format!("0x{:04x}", checksum), (10, 12));
        l.field("Source address", src.to_string(), (12, 16));
        l.field("Destination address", dst.to_string(), (16, 20));
        d.push(l);
        d.src = src.to_string();
        d.dst = dst.to_string();
        self.transport(p, &header, d, context);
    }

    fn ipv6(&mut self, p: &[u8], d: &mut Decoded, mut context: DecodeContext<'_>) {
        let Some(header) = Header::parse_truncated(p) else {
            return truncated(d, "IPv6", p.len());
        };
        let (src, dst) = (header.src, header.dst);
        let Some(payload_length) = be16(p, 4) else {
            return truncated(d, "IPv6", p.len());
        };
        let payload = usize::from(payload_length);
        let mut l = Layer::new("Internet Protocol Version 6", 0, (0, 40));
        l.summary = format!("Src: {src}, Dst: {dst}");
        l.field("Version", "6", (0, 1));
        let Some(version_class) = be16(p, 0) else {
            return truncated(d, "IPv6", p.len());
        };
        l.field(
            "Traffic class",
            format!("0x{:02x}", (version_class >> 4) as u8),
            (0, 2),
        );
        let Some(version_flow) = be32(p, 0) else {
            return truncated(d, "IPv6", p.len());
        };
        l.field(
            "Flow label",
            format!("0x{:05x}", version_flow & 0xfffff),
            (1, 4),
        );
        l.field("Payload length", payload.to_string(), (4, 6));
        l.field(
            "Next header",
            format!("{} ({})", ip_proto_name(p[6]), p[6]),
            (6, 7),
        );
        l.field("Hop limit", p[7].to_string(), (7, 8));
        l.field("Source address", src.to_string(), (8, 24));
        l.field("Destination address", dst.to_string(), (24, 40));
        d.src = src.to_string();
        d.dst = dst.to_string();
        if header.payload.start > 40 {
            l.field(
                "Extension headers",
                format!("{} bytes", header.payload.start - 40),
                (40, header.payload.start),
            );
        }
        l.range.1 = header.payload.start;
        d.push(l);
        context.complete &= 40 + payload <= p.len();
        self.transport(p, &header, d, context);
    }

    /// Decodes what follows the IP header. A fragment after the first
    /// carries no transport header, so the packet ends at IP. A first
    /// fragment carries the transport header and only the start of the
    /// payload: the header is shown, and the payload is incomplete, so no
    /// byte of it reaches stream reassembly or an application decoder.
    fn transport(
        &mut self,
        p: &[u8],
        header: &Header,
        d: &mut Decoded,
        mut context: DecodeContext<'_>,
    ) {
        let (at, end, proto) = (header.payload.start, header.payload.end, header.protocol);
        if let Some(fragment) = header.fragment.filter(|fragment| !fragment.is_atomic()) {
            d.tag("fragment");
            if fragment.offset != 0 {
                d.proto = match header.src {
                    IpAddr::V4(_) => "IPv4",
                    IpAddr::V6(_) => "IPv6",
                }
                .into();
                d.info = format!(
                    "Fragment of a {} packet (offset {}, {} bytes)",
                    ip_proto_name(proto),
                    fragment.offset,
                    end - at
                );
                return;
            }
            context.complete = false;
        }
        match proto {
            6 => self.tcp(p, header, d, context),
            17 => self.udp(p, header, d, context),
            1 => icmp(p, at, end, d, false),
            58 => icmp(p, at, end, d, true),
            other => {
                d.proto = ip_proto_name(other).into();
                d.info = format!("IP protocol {other}, {} bytes", end - at);
            }
        }
    }

    /// Decodes a TCP segment and gives it to the observer, whose
    /// connections' bytes go to their decoders.
    fn tcp(&mut self, p: &[u8], header: &Header, d: &mut Decoded, context: DecodeContext<'_>) {
        let (at, end) = (header.payload.start, header.payload.end);
        let Some(segment) = TcpHeader::read(&p[at..end]) else {
            return truncated(d, "TCP", end - at);
        };
        let payload = at + segment.len..end;
        // The observer gets what the copy holds of the packet: the headers
        // alone when the payload is not all here.
        let held = if context.complete {
            p
        } else {
            &p[..payload.start]
        };
        let packet = ObservedIpPacket::observed(
            Chunk::unpaid(held.to_vec()),
            Ingress {
                capture: Some(Capture {
                    number: self.packets,
                    at: context
                        .ingress
                        .capture
                        .map_or(Instant::ZERO, |capture| capture.at),
                    original_len: context
                        .ingress
                        .capture
                        .map_or(p.len(), |capture| capture.original_len),
                }),
                ..context.ingress
            },
        );
        let (reports, seen) = self.observe(PacketEvent::Packet(packet));
        let (mut rel_seq, mut rel_ack, mut retransmission) = (0, 0, false);
        let (mut dropped, mut late) = (false, false);
        for report in reports {
            match report {
                ObserverReport::Segment {
                    sequence,
                    acknowledgment,
                    retransmission: again,
                    ..
                } => (rel_seq, rel_ack, retransmission) = (sequence, acknowledgment, again),
                ObserverReport::Dropped { .. } => dropped = true,
                ObserverReport::Late { .. } => late = true,
                ObserverReport::Unwatched { .. } => {}
            }
        }
        let relative = (rel_seq, rel_ack);
        let options = segment.options();
        let notes = d.layers.len();
        d.push(segment.layer(at, relative, payload.len(), &options));
        d.src = endpoint(header.src, segment.ports.0);
        d.dst = endpoint(header.dst, segment.ports.1);
        d.proto = "TCP".into();
        let mut info = segment.info(relative, payload.len(), &options);
        if retransmission {
            d.tag("retransmission");
            info.push_str(" [retransmission]");
        }
        if segment.flags & transport::RST != 0 {
            d.tag("reset");
        }
        d.info = info;
        if dropped {
            d.tag("gap");
        }
        if late {
            // Payload after its direction ended: shown, never decoded.
            d.tag("late");
        }
        let layers = d.layers.len().checked_add(d.cut);
        let last = self.apply(seen, d, context.protocol, notes, Some(self.packets));
        if let Some((id, reverse)) = last
            && d.layers.len().checked_add(d.cut) == layers
            && self
                .connections
                .get(&id)
                .and_then(|watched| watched.conversation.as_ref())
                .is_some_and(|c| c.waiting(reverse))
        {
            d.info.push_str(" [part of a longer message]");
        }
    }

    /// Hands the TCP observer `event`, and takes what comes up: its
    /// reports, and what its connections carry, for [`apply`](Self::apply).
    /// A connection the observer opens gets credit for all it sends.
    fn observe(
        &mut self,
        event: PacketEvent<ObservedIpPacket>,
    ) -> (Vec<ObserverReport>, Vec<Observation>) {
        match self.world.enter(self.observer.now(), |room| {
            self.observer.deliver(room, event)
        }) {
            Ok(_) => {}
            Err(never) => match never {},
        }
        let reports = self.observer.observations().drain().collect();
        let mut seen = Vec::new();
        loop {
            let mut batch = Vec::new();
            self.world.enter(self.observer.now(), |room| {
                self.observer.send_above(room, |event| {
                    batch.push(event);
                    Admit::Taken
                })
            });
            if batch.is_empty() {
                break;
            }
            for event in batch {
                match event {
                    MuxEvent::Opened(child, connection, _) => {
                        match self.world.enter(self.observer.now(), |room| {
                            self.observer.command(room, child.grant(u64::MAX))
                        }) {
                            Ok(_) => {}
                            Err(never) => match never {},
                        }
                        let (_, low, high, _) = connection.key();
                        self.connections.insert(
                            child.id(),
                            Watched {
                                _child: child,
                                ports: (low.port(), high.port()),
                                endpoints: (connection.first, connection.second),
                                flip: connection.first != low,
                                conversation: None,
                                delivered: [0; 2],
                            },
                        );
                    }
                    MuxEvent::Child(id, event) => seen.push(Observation::Event(id, event)),
                    MuxEvent::Closed(id) => seen.push(Observation::Closed(id)),
                    MuxEvent::Credit(..) => {}
                    MuxEvent::Control(never) => match never {},
                }
            }
        }
        (reports, seen)
    }

    /// Feeds what the observer's connections carried to their decoders, in
    /// order, and returns the connection and direction that last got bytes.
    /// A gap resets a direction's decoders. An end goes to them with its
    /// cause: a clean end finishes them; any other end discards what they
    /// held, since what they waited for will not come.
    ///
    /// Each gap, and each end that is not clean, is noted on the layer at
    /// `notes`: which way, how many bytes are missing, and why the stream
    /// ended. A gap tags the packet `missing`. An end that cuts short a
    /// message the decoders were holding tags it `incomplete`.
    ///
    /// `packet` is the number of the packet `d` shows, whose bytes the
    /// decoders may point into: `None` for the end of the capture, which
    /// shows no packet.
    fn apply(
        &mut self,
        seen: Vec<Observation>,
        d: &mut Decoded,
        protocol: Option<&str>,
        notes: usize,
        packet: Option<u64>,
    ) -> Option<(ChildId, bool)> {
        let mut last = None;
        for observation in seen {
            let (id, event) = match observation {
                Observation::Closed(id) => {
                    self.connections.remove(&id);
                    continue;
                }
                Observation::Event(id, event) => (id, event),
            };
            let Some(watched) = self.connections.get_mut(&id) else {
                continue;
            };
            let reverse = match event.direction() {
                Direction::Forward => watched.flip,
                Direction::Reverse => !watched.flip,
            };
            let (low, high) = watched.ports;
            let ((from, to), direction) = (watched.endpoints, event.direction());
            let way = move || match direction {
                Direction::Forward => format!("{from} → {to}"),
                Direction::Reverse => format!("{to} → {from}"),
            };
            let (registry, keys) = (&self.registry, &self.keys);
            let open = || {
                Conversation::new(low, high, registry.clone(), keys.clone()).with_protocol(protocol)
            };
            match event {
                ObservedEvent::Data { bytes, source, .. } => {
                    let i = usize::from(reverse);
                    let place = Place {
                        stream_start: watched.delivered[i],
                        buf: 0,
                        offset: PacketPlacement::new(packet, self.packets)
                            .offset(source.map(|source| (source.packet, source.offset))),
                        len: bytes.len(),
                    };
                    watched.delivered[i] = watched.delivered[i].saturating_add(bytes.len() as u64);
                    let conversation = watched.conversation.get_or_insert_with(open);
                    conversation.data(reverse, &bytes, place, d);
                    last = Some((id, reverse));
                }
                ObservedEvent::Gap { missing, .. } => {
                    watched.conversation.get_or_insert_with(open).lost(reverse);
                    let missing = match missing {
                        Some(n) => format!("{}: {n} bytes were not captured", way()),
                        None => format!("{}: bytes were not captured", way()),
                    };
                    d.tag("missing");
                    d.note(notes, "Missing bytes", missing);
                }
                ObservedEvent::End { cause, .. } => {
                    let cut = watched
                        .conversation
                        .as_mut()
                        .is_some_and(|conversation| conversation.end_captured(reverse, cause, d));
                    let why = match cause {
                        Termination::Fin => continue,
                        Termination::Reset => "reset",
                        Termination::Truncated => "the capture ended with bytes missing",
                        Termination::Evicted => {
                            "no longer followed, to stay within the observer's bounds"
                        }
                        Termination::Replaced => "a new connection on the same endpoints began",
                        Termination::Finalized => "the capture ended before the sender closed it",
                    };
                    let mut end = format!("{}: {why}", way());
                    if cut {
                        end.push_str(", cutting a message short");
                    }
                    d.note(notes, "Stream end", end);
                }
            }
        }
        last
    }

    /// Decodes a UDP datagram, and gives its payload to its conversation.
    fn udp(&mut self, p: &[u8], header: &Header, d: &mut Decoded, context: DecodeContext<'_>) {
        let (at, end) = (header.payload.start, header.payload.end);
        let u = &p[at..end];
        let Some(udp) = UdpHeader::read(u) else {
            return truncated(d, "UDP", u.len());
        };
        let (sport, dport) = udp.ports;
        // The datagram is as long as its header says, if the packet holds that
        // much: bytes after it are not part of it. A copy that does not hold
        // the whole packet, such as a first fragment, cannot be held to the
        // length its header says.
        let datagram = fictionet::stdlib::network::udp::Datagram::parse(u);
        let short = context.complete && datagram.is_none();
        let end = datagram.map_or(end, |datagram| at + 8 + datagram.payload().len());
        d.push(udp.layer(at));
        d.src = endpoint(header.src, sport);
        d.dst = endpoint(header.dst, dport);
        d.proto = "UDP".into();
        d.info = udp.info(end - at - 8);
        if short {
            d.info.push_str(" [bad length]");
            d.tag("malformed");
            return;
        }
        if !context.complete {
            return;
        }
        let body = (at + 8, end);
        let bytes = &p[body.0..body.1];
        let (src, dst) = (
            SocketAddr::new(header.src, sport),
            SocketAddr::new(header.dst, dport),
        );
        let scope = context.ingress.scope;
        let key = if src <= dst {
            (scope, src, dst)
        } else {
            (scope, dst, src)
        };
        if !self.udp.contains_key(&key) && self.udp.len() >= UDP_CONVERSATIONS {
            let oldest = self
                .udp
                .iter()
                .min_by_key(|(_, conversation)| conversation.last)
                .map(|(key, _)| *key);
            if let Some(oldest) = oldest {
                self.udp.remove(&oldest);
            }
        }
        let conversation = self.udp.entry(key).or_insert_with(|| Datagrams {
            first: src,
            ports: (sport, dport),
            protocol: None,
            last: 0,
        });
        conversation.last = self.packets;
        let reverse = src != conversation.first;
        if conversation.protocol.is_none() {
            conversation.protocol = self
                .registry
                .open(
                    Selection {
                        transport: fictionet::stdlib::network::Transport::Udp,
                        ports: conversation.ports,
                        protocol: context.protocol,
                        alpn: None,
                        first: bytes.get(..bytes.len().min(64)).unwrap_or_default(),
                    },
                    &self.keys,
                )
                .ok();
        }
        if let Some(protocol) = &mut conversation.protocol {
            let place = Place {
                stream_start: 0,
                buf: 0,
                offset: Some(body.0),
                len: bytes.len(),
            };
            protocol.datagram(reverse, bytes, place, d);
        }
    }
}

/// What came up from the TCP observer for the decoders.
enum Observation {
    /// An event of one connection.
    Event(ChildId, ObservedEvent),
    /// The connection is gone.
    Closed(ChildId),
}

fn truncated(d: &mut Decoded, what: &str, len: usize) {
    d.proto = what.into();
    d.info = format!("Truncated {what} header ({len} bytes)");
    d.tag("malformed");
}

/// Decodes the ICMP or ICMPv6 message at `at..end` in `p`.
fn icmp(p: &[u8], at: usize, end: usize, d: &mut Decoded, v6: bool) {
    let Some(message) = IcmpMessage::read(&p[at..end], v6) else {
        return truncated(d, if v6 { "ICMPv6" } else { "ICMP" }, end - at);
    };
    let (layer, info) = message.present(at, end);
    d.push(layer);
    d.proto = message.protocol().into();
    d.info = info;
}

fn push_hex(out: &mut String, b: &[u8]) {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    out.reserve(b.len() * 2);
    for &x in b {
        out.push(DIGITS[(x >> 4) as usize] as char);
        out.push(DIGITS[(x & 15) as usize] as char);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_key_log_evicts_unclaimed_lines_at_its_bound() {
        let log = KeyLog::default();
        let line = || KeyLine {
            label: "CLIENT_TRAFFIC_SECRET_0".into(),
            client_random: vec![1; 32],
            secret: vec![2; 32],
        };
        log.extend([line()]);
        let oldest = log
            .read_new(&[1; 32], &mut Seen::default(), |lines| lines[0].clone())
            .unwrap();
        log.extend((0..4096).map(|_| line()));
        log.read_new(&[1; 32], &mut Seen::default(), |lines| {
            assert_eq!(lines.len(), 4096);
            assert!(!lines.iter().any(|line| Arc::ptr_eq(line, &oldest)));
        })
        .unwrap();
        log.extend([KeyLine {
            label: "SERVER_TRAFFIC_SECRET_0".into(),
            client_random: vec![2; 32],
            secret: vec![3; 32],
        }]);
        assert_eq!(
            log.read_new(&[2; 32], &mut Seen::default(), |lines| lines.len()),
            Some(1)
        );
        assert_eq!(log.shared.held.lock().ordered.len(), 4096);
    }

    #[test]
    fn an_ended_tls_session_keeps_unclaimed_keys() {
        for ending in [Some(Termination::Fin), Some(Termination::Reset), None] {
            let log = KeyLog::default();
            log.extend([KeyLine {
                label: "CLIENT_TRAFFIC_SECRET_0".into(),
                client_random: vec![7; 32],
                secret: vec![1; 32],
            }]);
            let mut session = tls::TlsSession::new((40000, 443), Registry::default(), log.clone());
            let mut hello = vec![22, 3, 3, 0, 47, 1, 0, 0, 43, 3, 3];
            hello.extend_from_slice(&[7; 32]);
            hello.extend_from_slice(&[0, 0, 2, 0x13, 1, 1, 0, 0, 0]);
            session.data(false, &hello, Place::default(), &mut Decoded::default());
            assert_eq!(
                log.read_new(&[7; 32], &mut Seen::default(), |lines| lines.len()),
                Some(1)
            );
            if let Some(ending) = ending {
                session.end(false, ending, &mut Decoded::default());
                assert_eq!(
                    log.read_new(&[7; 32], &mut Seen::default(), |lines| lines.len()),
                    Some(1)
                );
                session.end(true, ending, &mut Decoded::default());
                assert_eq!(
                    log.read_new(&[7; 32], &mut Seen::default(), |lines| lines.len())
                        .unwrap_or(0),
                    1
                );
            }
            drop(session);
            assert_eq!(
                log.read_new(&[7; 32], &mut Seen::default(), |lines| lines.len())
                    .unwrap_or(0),
                1
            );
        }
    }

    /// A reader reads the key log again only once it has grown, and then
    /// gets every line, the ones it saw before included.
    #[test]
    fn a_key_log_is_read_again_only_once_it_grows() {
        let line = |label: &str| KeyLine {
            label: label.into(),
            client_random: vec![1; 32],
            secret: vec![2; 32],
        };
        let log = KeyLog::default();
        let mut seen = Seen::default();
        let count = |lines: &[Arc<KeyEntry>]| lines.len();
        assert_eq!(log.read_new(&[1; 32], &mut seen, count), None);
        log.extend([line("CLIENT_TRAFFIC_SECRET_0")]);
        assert_eq!(log.read_new(&[1; 32], &mut seen, count), Some(1));
        assert_eq!(log.read_new(&[1; 32], &mut seen, count), None);
        log.clone().extend([line("SERVER_TRAFFIC_SECRET_0")]);
        assert_eq!(log.read_new(&[1; 32], &mut seen, count), Some(2));
        assert_eq!(log.read_new(&[1; 32], &mut seen, count), None);
        assert_eq!(log.read_new(&[1; 32], &mut Seen::default(), count), Some(2));
    }

    #[test]
    fn capture_context_separates_overlapping_connections_and_keeps_packet_identity() {
        let mut dissector = Dissector::default();
        let scopes = fictionet::stdlib::network::packet::Scopes::default();
        let networks = [Scope::ROOT, scopes.tunnel(), scopes.tunnel()];
        let syn = tcp(40000, 80, 100, 0x02, b"");
        for (index, scope) in networks.into_iter().enumerate() {
            let ingress = Ingress {
                scope,
                link: 7,
                capture: Some(Capture {
                    number: 100 + index as u64,
                    at: Instant::ZERO + std::time::Duration::from_secs(9),
                    original_len: syn.len(),
                }),
            };
            let decoded = dissector.decode_captured(&syn, None, true, ingress);
            assert_eq!(decoded.ingress, Some(ingress));
            assert_eq!(dissector.observer.layer().connections(), index + 1);
            let replacement = Ingress {
                link: 19,
                ..ingress
            };
            dissector.decode_captured(&syn, None, true, replacement);
            assert_eq!(dissector.observer.layer().connections(), index + 1);
        }
        for scope in networks {
            let request = tcp(40000, 80, 101, 0x18, b"GET / HTTP/1.1\r\n\r\n");
            let ingress = Ingress {
                scope,
                link: 19,
                capture: Some(Capture {
                    number: 900,
                    at: Instant::ZERO,
                    original_len: request.len(),
                }),
            };
            let decoded = dissector.decode_captured(&request, None, true, ingress);
            assert!(!decoded.tags.contains(&"retransmission"));
            assert!(decoded.level() > 0);
            assert!(decoded.extra.is_empty());
        }
    }

    #[test]
    fn capture_wire_length_prevents_decoding_missing_payload() {
        let request = tcp(40000, 80, 101, 0x18, b"GET / HTTP/1.1\r\n\r\n");
        let ingress = Ingress {
            capture: Some(Capture {
                number: 7,
                at: Instant::ZERO,
                original_len: request.len() + 10,
            }),
            ..Ingress::default()
        };
        let decoded = Dissector::default().decode_captured(&request, None, true, ingress);
        assert_eq!(decoded.level(), 0);
        assert_eq!(decoded.ingress, Some(ingress));
    }

    #[test]
    fn repeated_capture_numbers_do_not_alias_buffered_observations() {
        let mut dissector = Dissector::default();
        let first = b"GET /first HTTP/1.1\r\n\r\n";
        let second = b"GET /second HTTP/1.1\r\n\r\n";
        let packets = [
            tcp(40000, 80, 100, 0x02, b""),
            tcp(40000, 80, 101 + first.len() as u32, 0x18, second),
            tcp(40000, 80, 101, 0x18, first),
        ];
        let mut result = Decoded::default();
        let mut observations = std::collections::BTreeSet::new();
        for (index, packet) in packets.iter().enumerate() {
            let ingress = Ingress {
                link: index as u32,
                capture: Some(Capture {
                    number: 7,
                    at: Instant::ZERO,
                    original_len: packet.len(),
                }),
                ..Ingress::default()
            };
            result = dissector.decode_captured(packet, None, true, ingress);
            assert_eq!(result.ingress, Some(ingress));
            assert!(observations.insert(result.observation.unwrap()));
        }
        let application: Vec<_> = result
            .layers
            .iter()
            .filter(|layer| layer.name == "Hypertext Transfer Protocol")
            .collect();
        assert_eq!(application.len(), 2);
        assert_eq!(application[0].buf, 0);
        assert_ne!(application[1].buf, 0);
    }

    #[test]
    fn capture_networks_keep_udp_conversations_separate_with_one_limit() {
        let mut dissector = Dissector::default();
        let scopes = fictionet::stdlib::network::packet::Scopes::default();
        let packet = udp4(([10, 0, 0, 2], 40000), ([10, 0, 0, 1], 9000), b"data");
        for index in 0..UDP_CONVERSATIONS + 3 {
            let ingress = Ingress {
                scope: scopes.tunnel(),
                ..Ingress::default()
            };
            dissector.decode_captured(&packet, None, true, ingress);
            assert_eq!(dissector.udp.len(), (index + 1).min(UDP_CONVERSATIONS));
        }
    }

    fn ipv4(proto: u8, src: [u8; 4], dst: [u8; 4], body: &[u8]) -> Vec<u8> {
        let mut p = vec![0x45, 0, 0, 0, 0, 1, 0x40, 0, 64, proto, 0, 0];
        p.extend_from_slice(&src);
        p.extend_from_slice(&dst);
        p.extend_from_slice(body);
        let len = p.len() as u16;
        p[2..4].copy_from_slice(&len.to_be_bytes());
        p
    }

    #[test]
    fn a_headers_only_copy_keeps_transport_without_application_payload() {
        let packet = tcp(
            40000,
            80,
            1,
            0x18,
            b"GET / HTTP/1.1\r\nHost: site.test\r\n\r\n",
        );
        let mut dissector = Dissector::default();
        let decoded = dissector.decode_with(&packet, Some("http1"), false);
        assert_eq!(decoded.proto, "TCP");
        assert!(
            decoded
                .layers
                .iter()
                .any(|layer| layer.name == "Transmission Control Protocol")
        );
        assert!(
            !decoded
                .layers
                .iter()
                .any(|layer| layer.name == "Hypertext Transfer Protocol")
        );
        let decoded = dissector.decode(&packet[..packet.len() - 1]);
        assert_eq!(decoded.proto, "TCP");
        assert!(
            !decoded
                .layers
                .iter()
                .any(|layer| layer.name == "Hypertext Transfer Protocol")
        );
    }

    #[test]
    fn a_ping_is_decoded() {
        let mut echo = vec![8, 0, 0, 0, 0x12, 0x34, 0, 7];
        echo.extend_from_slice(&[0; 16]);
        let d = Dissector::default().decode(&ipv4(1, [10, 0, 0, 2], [10, 0, 0, 1], &echo));
        assert_eq!(
            (d.src.as_str(), d.dst.as_str(), d.proto.as_str()),
            ("10.0.0.2", "10.0.0.1", "ICMP")
        );
        assert_eq!(d.info, "Echo (ping) request id=0x1234, seq=7");
        assert_eq!(d.layers.len(), 2);
        assert_eq!(d.layers[1].fields[3].range, Some((24, 26)));
    }

    #[test]
    fn ipv6_authentication_headers_use_the_shared_ip_walker() {
        use fictionet::stdlib::network::ip;

        let mut payload = vec![58, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2];
        payload.extend_from_slice(&[128, 0, 0, 0, 0x12, 0x34, 0, 7]);
        let packet = ip::packet(
            "2001:db8::1".parse().unwrap(),
            "2001:db8::2".parse().unwrap(),
            51,
            &payload,
        );
        let header = Header::parse(&packet[..]).unwrap();
        let decoded = Dissector::default().decode(&packet[..]);
        assert_eq!(decoded.proto, "ICMPv6");
        assert_eq!(decoded.src, header.src.to_string());
        assert_eq!(decoded.dst, header.dst.to_string());
        assert_eq!(decoded.layers[0].range, (0, header.payload.start));
        assert_eq!(
            decoded.layers[1].range,
            (header.payload.start, packet.len())
        );
        assert!(decoded.info.contains("Echo (ping) request"));
    }

    #[test]
    fn a_syn_shows_its_flags_and_options() {
        let mut syn = vec![
            0xc3, 0x50, 0, 80, 0, 0, 0, 100, 0, 0, 0, 0, 0x60, 0x02, 0xfa, 0xf0, 0, 0, 0, 0,
        ];
        syn.extend_from_slice(&[2, 4, 0x05, 0xb4]);
        let d = Dissector::default().decode(&ipv4(6, [10, 0, 0, 2], [203, 0, 113, 10], &syn));
        assert_eq!(d.src, "10.0.0.2:50000");
        assert_eq!(d.dst, "203.0.113.10:80");
        assert_eq!(d.info, "50000 → 80 [SYN] Seq=0 Win=64240 Len=0 MSS=1460");
    }

    /// A TCP segment: a 20-byte header and the payload.
    fn segment(sport: u16, dport: u16, seq: u32, flags: u8, payload: &[u8]) -> Vec<u8> {
        let mut t = vec![0u8; 20];
        t[0..2].copy_from_slice(&sport.to_be_bytes());
        t[2..4].copy_from_slice(&dport.to_be_bytes());
        t[4..8].copy_from_slice(&seq.to_be_bytes());
        t[12] = 0x50;
        t[13] = flags;
        t.extend_from_slice(payload);
        t
    }

    fn tcp(sport: u16, dport: u16, seq: u32, flags: u8, payload: &[u8]) -> Vec<u8> {
        ipv4(
            6,
            [10, 0, 0, 2],
            [10, 0, 0, 1],
            &segment(sport, dport, seq, flags, payload),
        )
    }

    const V6_SRC: &str = "2001:db8::2";
    const V6_DST: &str = "2001:db8::1";

    fn ipv6(proto: u8, body: &[u8]) -> Vec<u8> {
        fictionet::stdlib::network::ip::packet(
            V6_SRC.parse().unwrap(),
            V6_DST.parse().unwrap(),
            proto,
            body,
        )
        .to_vec()
    }

    /// The first `cut` bytes of an IPv4 packet's payload as its first
    /// fragment, and the rest as the second.
    fn fragments4(packet: &[u8], cut: usize) -> (Vec<u8>, Vec<u8>) {
        let fragment = |flags: u16, body: &[u8]| {
            let mut f = packet[..20].to_vec();
            f[6..8].copy_from_slice(&flags.to_be_bytes());
            f.extend_from_slice(body);
            let total = f.len() as u16;
            f[2..4].copy_from_slice(&total.to_be_bytes());
            fictionet::stdlib::network::ip::set_header_checksum(&mut f[..20]);
            f
        };
        (
            fragment(0x2000, &packet[20..20 + cut]),
            fragment((cut / 8) as u16, &packet[20 + cut..]),
        )
    }

    /// An IPv6 packet whose Fragment header carries `body` of protocol
    /// `proto` at `offset`.
    fn fragment6(proto: u8, offset: usize, more: bool, body: &[u8]) -> Vec<u8> {
        let mut f = vec![proto, 0];
        f.extend_from_slice(&(offset as u16 | u16::from(more)).to_be_bytes());
        f.extend_from_slice(&7u32.to_be_bytes());
        f.extend_from_slice(body);
        ipv6(44, &f)
    }

    /// `payload` of protocol `proto` as two IPv6 fragments, cut `cut`
    /// bytes in.
    fn fragments6(proto: u8, payload: &[u8], cut: usize) -> (Vec<u8>, Vec<u8>) {
        (
            fragment6(proto, 0, true, &payload[..cut]),
            fragment6(proto, cut, false, &payload[cut..]),
        )
    }

    /// Both families: the name, the addresses, a whole packet of a
    /// transport payload, and the same payload as two fragments.
    type Whole = fn(u8, &[u8]) -> Vec<u8>;
    type Split = fn(u8, &[u8], usize) -> (Vec<u8>, Vec<u8>);
    const FAMILIES: [(&str, &str, &str, Whole, Split); 2] = [
        (
            "IPv4",
            "10.0.0.2",
            "10.0.0.1",
            |proto, body| ipv4(proto, [10, 0, 0, 2], [10, 0, 0, 1], body),
            |proto, body, cut| fragments4(&ipv4(proto, [10, 0, 0, 2], [10, 0, 0, 1], body), cut),
        ),
        ("IPv6", V6_SRC, V6_DST, ipv6, fragments6),
    ];

    fn has_layer(d: &Decoded, name: &str) -> bool {
        d.layers.iter().any(|layer| layer.name == name)
    }

    /// A first fragment shows its TCP header, ports and flags, but holds
    /// only the start of the segment's payload, so nothing in it is
    /// decoded as a message, and none of it enters the stream. A fragment
    /// after the first shows no ports.
    #[test]
    fn a_first_fragment_shows_tcp_and_decodes_no_message() {
        // The first request ends inside the first fragment: 20 bytes of
        // TCP header and 24 of payload, a multiple of 8.
        let request = b"GET / HTTP/1.1\r\n\r\nGET /two HTTP/1.1\r\nHost: example.test\r\n\r\n";
        for (family, src, dst, whole, split) in FAMILIES {
            let mut dis = Dissector::default();
            dis.decode(&whole(6, &segment(40000, 80, 100, 0x02, b"")));
            let data = segment(40000, 80, 101, 0x18, request);
            let (first, second) = split(6, &data, 20 + 24);
            let d = dis.decode(&first);
            assert_eq!(d.proto, "TCP", "{family}");
            assert!(d.tags.contains(&"fragment"), "{family}: {:?}", d.tags);
            assert_eq!(
                (d.src.as_str(), d.dst.as_str()),
                (
                    endpoint(src.parse().unwrap(), 40000).as_str(),
                    endpoint(dst.parse().unwrap(), 80).as_str()
                ),
                "{family}"
            );
            assert!(
                d.info.contains("PSH") && d.info.contains("ACK"),
                "{family}: {}",
                d.info
            );
            assert!(
                !has_layer(&d, "Hypertext Transfer Protocol"),
                "{family}: a partial payload is not a message"
            );
            let d = dis.decode(&second);
            assert_eq!(d.proto, family);
            assert!(d.tags.contains(&"fragment"), "{family}: {:?}", d.tags);
            assert_eq!(
                (d.src.as_str(), d.dst.as_str()),
                (src, dst),
                "{family}: no ports after the first fragment"
            );
            assert!(!has_layer(&d, "Transmission Control Protocol"), "{family}");
            // The segment sent whole decodes from its first byte, so both
            // requests are found in this packet alone: the fragment left
            // nothing in the stream.
            let d = dis.decode(&whole(6, &data));
            let http: Vec<_> = d
                .layers
                .iter()
                .filter(|layer| layer.name == "Hypertext Transfer Protocol")
                .collect();
            assert_eq!(http.len(), 2, "{family}: {}", d.info);
            assert!(http.iter().all(|layer| layer.buf == 0), "{family}");
            assert!(!d.tags.contains(&"retransmission"), "{family}");
        }
    }

    /// A first fragment shows its UDP header and ports. Its payload is
    /// only the start of the datagram, so the length its header says is
    /// not a fault, and nothing in it is decoded as a message. A fragment
    /// after the first shows no ports.
    #[test]
    fn a_first_fragment_shows_udp_and_decodes_no_message() {
        // A query for example.test, type A: 8 bytes of UDP header and 16
        // of the query go in the first fragment.
        let mut q = vec![0x12, 0x34, 0x01, 0x00, 0, 1, 0, 0, 0, 0, 0, 0];
        q.extend_from_slice(b"\x07example\x04test\x00\x00\x01\x00\x01");
        let mut udp = vec![0xc0, 0x00, 0, 53, 0, (8 + q.len()) as u8, 0, 0];
        udp.extend_from_slice(&q);
        for (family, src, dst, whole, split) in FAMILIES {
            let mut dis = Dissector::default();
            assert_eq!(dis.decode(&whole(17, &udp)).proto, "DNS", "{family}");
            let (first, second) = split(17, &udp, 24);
            let d = dis.decode(&first);
            assert_eq!(d.proto, "UDP", "{family}");
            assert!(d.tags.contains(&"fragment"), "{family}: {:?}", d.tags);
            assert!(!d.tags.contains(&"malformed"), "{family}: {}", d.info);
            assert_eq!(
                (d.src.as_str(), d.dst.as_str()),
                (
                    endpoint(src.parse().unwrap(), 49152).as_str(),
                    endpoint(dst.parse().unwrap(), 53).as_str()
                ),
                "{family}"
            );
            let d = dis.decode(&second);
            assert_eq!(d.proto, family);
            assert!(d.tags.contains(&"fragment"), "{family}: {:?}", d.tags);
            assert_eq!(
                (d.src.as_str(), d.dst.as_str()),
                (src, dst),
                "{family}: no ports after the first fragment"
            );
            assert!(!has_layer(&d, "User Datagram Protocol"), "{family}");
        }
    }

    /// An IPv6 Fragment header at offset 0 with no more to come wraps a
    /// whole packet (RFC 6946), which is decoded as one.
    #[test]
    fn an_atomic_ipv6_fragment_is_a_whole_packet() {
        let mut dis = Dissector::default();
        dis.decode(&ipv6(6, &segment(40000, 80, 100, 0x02, b"")));
        let data = segment(40000, 80, 101, 0x18, b"GET / HTTP/1.1\r\n\r\n");
        let d = dis.decode(&fragment6(6, 0, false, &data));
        assert_eq!(d.proto, "HTTP");
        assert!(!d.tags.contains(&"fragment"), "{:?}", d.tags);
    }

    #[test]
    fn a_dns_query_is_decoded() {
        // A query for example.test, type A.
        let mut q = vec![0x12, 0x34, 0x01, 0x00, 0, 1, 0, 0, 0, 0, 0, 0];
        q.extend_from_slice(b"\x07example\x04test\x00\x00\x01\x00\x01");
        let mut udp = vec![0xc0, 0x00, 0, 53, 0, (8 + q.len()) as u8, 0, 0];
        udp.extend_from_slice(&q);
        let d = Dissector::default().decode(&ipv4(17, [10, 0, 0, 2], [10, 0, 0, 1], &udp));
        assert_eq!(d.proto, "DNS");
        assert_eq!(d.info, "Standard query 0x1234 A example.test");
        // The message is in the packet, so its fields point there.
        let dns = d.layers.last().unwrap();
        assert_eq!((dns.buf, dns.fields[0].range), (0, Some((28, 30))));
    }

    /// A request cut over two segments, and the second arriving first, is
    /// shown whole on the packet that completes it.
    #[test]
    fn http_is_reassembled_across_segments() {
        let mut dis = Dissector::default();
        let request = b"GET /count HTTP/1.1\r\nHost: example.test\r\n\r\n";
        dis.decode(&tcp(40000, 80, 100, 0x02, b""));
        let second = dis.decode(&tcp(40000, 80, 111, 0x18, &request[10..]));
        assert_eq!(second.proto, "TCP");
        let first = dis.decode(&tcp(40000, 80, 101, 0x18, &request[..10]));
        assert_eq!(
            (first.proto.as_str(), first.info.as_str()),
            ("HTTP", "GET /count HTTP/1.1")
        );
        let http = first.layers.last().unwrap();
        assert_eq!(
            http.buf, 1,
            "the request spans packets, so it has a buffer of its own"
        );
        assert_eq!(first.extra[0].1, request);
        assert!(
            http.fields
                .iter()
                .any(|f| f.name == "Host" && f.value == "example.test")
        );
        // The same bytes again are a retransmission, and decode to nothing new.
        let again = dis.decode(&tcp(40000, 80, 101, 0x18, &request[..10]));
        assert!(again.tags.contains(&"retransmission"));
        assert_eq!(again.proto, "TCP");
    }

    fn tcp_back(seq: u32, flags: u8, payload: &[u8]) -> Vec<u8> {
        let mut p = tcp(80, 40000, seq, flags, payload);
        // Swap the addresses: from 10.0.0.1 to 10.0.0.2.
        p[12..16].copy_from_slice(&[10, 0, 0, 1]);
        p[16..20].copy_from_slice(&[10, 0, 0, 2]);
        p
    }

    #[test]
    fn fast_open_and_retransmission_state_are_kept() {
        for ack in [101u32, 103] {
            let mut dis = Dissector::default();
            dis.decode(&tcp(40000, 80, 100, 0x02, b"ab"));
            let mut syn_ack = tcp_back(500, 0x12, b"");
            syn_ack[28..32].copy_from_slice(&ack.to_be_bytes());
            dis.decode(&syn_ack);
            let repeated = dis.decode(&tcp(40000, 80, 101, 0x18, b"ab"));
            assert!(repeated.info.contains("Seq=1 "));
            assert!(repeated.tags.contains(&"retransmission"));
            let next = dis.decode(&tcp(40000, 80, 103, 0x18, b"cd"));
            assert!(next.info.contains("Seq=3 "));
            assert!(!next.tags.contains(&"retransmission"));
        }
    }

    /// A response to HEAD has no body, whatever its content-length says,
    /// so the next response is still found.
    #[test]
    fn a_head_response_has_no_body() {
        let mut dis = Dissector::default();
        dis.decode(&tcp(40000, 80, 100, 0x02, b""));
        dis.decode(&tcp_back(500, 0x12, b""));
        dis.decode(&tcp(
            40000,
            80,
            101,
            0x18,
            b"HEAD / HTTP/1.1\r\n\r\nGET / HTTP/1.1\r\n\r\n",
        ));
        let first = dis.decode(&tcp_back(
            501,
            0x18,
            b"HTTP/1.1 200 OK\r\ncontent-length: 100\r\n\r\n",
        ));
        assert_eq!(first.info, "HTTP/1.1 200 OK");
        let second = dis.decode(&tcp_back(
            541,
            0x18,
            b"HTTP/1.1 404 Not Found\r\ncontent-length: 0\r\n\r\n",
        ));
        assert_eq!(second.info, "HTTP/1.1 404 Not Found");
    }

    /// A FIN in the middle of an HTTP/2 header block ends the stream there,
    /// so the incomplete block is reported. A reset ends it without
    /// claiming a clean end, so nothing is. Either way, payload captured
    /// after the end is shown at the TCP level and tagged late. It never
    /// reaches the finished decoders, so the header block it would complete
    /// is not made up from it.
    #[test]
    fn captured_payload_after_close_is_late_and_not_decoded() {
        for flags in [0x11, 0x14] {
            let mut dis = Dissector::default();
            let mut first = fictionet::stdlib::protocols::http2::PREFACE.to_vec();
            first.extend(h2_frame(1, 0, 1, &[0x82]));
            dis.decode(&tcp(40000, 80, 100, 2, b""));
            dis.decode(&tcp(40000, 80, 101, 0x18, &first));
            let end = 101 + first.len() as u32;
            let close = dis.decode(&tcp(40000, 80, end, flags, b""));
            assert_eq!(
                close.tags.contains(&"malformed"),
                flags & 1 != 0,
                "{}",
                close.info
            );
            let next = end + u32::from(flags & 1 != 0);
            let late = dis.decode(&tcp(40000, 80, next, 0x18, &h2_frame(9, 4, 1, &[0x84])));
            assert_eq!(late.proto, "TCP");
            assert!(late.tags.contains(&"late"), "{:?}", late.tags);
            assert!(!late.info.contains("CONTINUATION"), "{}", late.info);
            assert!(!late.tags.contains(&"malformed"));
        }
    }

    /// Segments held across the point where sequence numbers wrap are
    /// delivered in order, and an early FIN does not eat a byte.
    #[test]
    fn reassembly_across_the_wrap_and_an_early_fin() {
        let mut dis = Dissector::default();
        let request = b"GET /wrap HTTP/1.1\r\nHost: x\r\n\r\n";
        let isn = u32::MAX - 10;
        dis.decode(&tcp(40000, 80, isn, 0x02, b""));
        let (a, b) = request.split_at(10);
        // The second half, past the wrap, comes first, with a FIN.
        dis.decode(&tcp(40000, 80, isn.wrapping_add(11), 0x19, b));
        let done = dis.decode(&tcp(40000, 80, isn.wrapping_add(1), 0x18, a));
        assert_eq!(done.info, "GET /wrap HTTP/1.1");
    }

    /// When the endpoint that sorts second opens a new connection on the
    /// same ports, the old connection's decoders are dropped: a request
    /// that waited for its body does not eat the new one.
    #[test]
    fn a_new_connection_on_the_same_ports_starts_over() {
        let mut dis = Dissector::default();
        dis.decode(&tcp(40000, 80, 100, 0x02, b""));
        dis.decode(&tcp(
            40000,
            80,
            101,
            0x18,
            b"POST / HTTP/1.1\r\ncontent-length: 100\r\n\r\n",
        ));
        dis.decode(&tcp(40000, 80, 5000, 0x02, b""));
        let d = dis.decode(&tcp(40000, 80, 5001, 0x18, b"GET /new HTTP/1.1\r\n\r\n"));
        assert_eq!(d.info, "GET /new HTTP/1.1");
        // A SYN-ACK that answers the SYN keeps what the SYN carried, whether
        // it acknowledges the SYN's data (TCP Fast Open) or only the SYN.
        for ack in [9001u32, 9010] {
            let mut dis = Dissector::default();
            dis.decode(&tcp(40000, 80, 9000, 0x02, b"GET /fast"));
            let mut syn_ack = tcp_back(700, 0x12, b"");
            syn_ack[28..32].copy_from_slice(&ack.to_be_bytes());
            dis.decode(&syn_ack);
            let rest = tcp(40000, 80, 9010, 0x18, b" HTTP/1.1\r\n\r\n");
            assert_eq!(dis.decode(&rest).info, "GET /fast HTTP/1.1", "ack {ack}");
        }
    }

    /// One packet that fills a gap can release many held segments at once.
    /// What it decodes to is bounded, and the HPACK table still follows
    /// every header block.
    #[test]
    fn one_packet_decodes_to_a_bounded_detail() {
        let mut dis = Dissector::default();
        dis.decode(&tcp(40000, 80, 100, 0x02, b""));
        // The preface, and a block that adds x: 4,000 bytes to the table.
        let mut block = vec![0x40, 0x01, b'x', 0x7f, 0xa1, 0x1e];
        block.extend(std::iter::repeat_n(b'v', 4000));
        let mut first = b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n".to_vec();
        first.extend(h2_frame(1, 0x4, 1, &block));
        dis.decode(&tcp(40000, 80, 101, 0x18, &first));
        let base = 101 + first.len() as u32;
        // Each segment holds four blocks that name that entry 16 times:
        // 256 KB of headers a segment, from 100 bytes.
        let mut segment = Vec::new();
        for stream in [3, 5, 7, 9] {
            segment.extend(h2_frame(1, 0x4, stream, &[0xbe; 16]));
        }
        for k in (1..256).rev() {
            dis.decode(&tcp(40000, 80, base + k * 100, 0x18, &segment));
        }
        let d = dis.decode(&tcp(40000, 80, base, 0x18, &segment));
        let kept: usize = d
            .layers
            .iter()
            .flat_map(|l| &l.fields)
            .map(|f| f.value.len())
            .sum();
        assert!(kept <= MAX_DETAIL, "{kept} bytes of fields");
        assert!(d.layers_json().len() < 2 * MAX_DETAIL);
        assert!(d.info.len() < 2048);
        assert_eq!(d.layers.last().unwrap().name, "Not shown");
        // The table is still known.
        let d = dis.decode(&tcp(
            40000,
            80,
            base + 256 * 100,
            0x18,
            &h2_frame(1, 0x4, 11, &[0xbe]),
        ));
        let x = d
            .layers
            .last()
            .unwrap()
            .fields
            .iter()
            .find(|f| f.name == "x")
            .unwrap();
        assert_eq!(x.value.len(), 4000);
    }

    #[test]
    fn reassembly_gap_resets_the_http2_header_table() {
        use fictionet::stdlib::network::observer::Limits;
        let child_scopes = ScopeSource::default();
        let mut dis = Dissector {
            child_scopes: child_scopes.clone(),
            observer: tcp_observer(
                &child_scopes,
                Limits {
                    segments: 1,
                    ..Limits::default()
                },
            ),
            ..Dissector::default()
        };
        dis.decode(&tcp(40000, 80, 100, 0x02, b""));
        let mut first = b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n".to_vec();
        first.extend(h2_frame(1, 0x4, 1, b"\x40\x01x\x01y"));
        let initial = dis.decode(&tcp(40000, 80, 101, 0x18, &first));
        assert!(
            initial
                .layers
                .iter()
                .any(|l| l.fields.iter().any(|f| f.name == "x" && f.value == "y"))
        );
        let next = 101 + first.len() as u32;
        let indexed = h2_frame(1, 0x4, 3, &[0xbe]);
        dis.decode(&tcp(40000, 80, next + 10, 0x18, &indexed));
        let resumed = dis.decode(&tcp(40000, 80, next + 100, 0x18, b"dropped"));
        assert!(
            !resumed
                .layers
                .iter()
                .any(|l| l.fields.iter().any(|f| f.name == "x" && f.value == "y"))
        );
        assert_eq!(resumed.proto, "TCP");
        assert_eq!(resumed.layers.len(), 2);
        assert!(resumed.extra.is_empty());
        assert!(!resumed.tags.contains(&"gap"));
        let following = dis.decode(&tcp(
            40000,
            80,
            next + 10 + indexed.len() as u32,
            0x18,
            &indexed,
        ));
        assert_eq!(following.proto, "TCP");
        assert_eq!(following.layers.len(), 2);
    }

    #[test]
    fn reassembly_gap_before_the_first_bytes_also_stops_http2() {
        use fictionet::stdlib::network::observer::Limits;
        let child_scopes = ScopeSource::default();
        let mut dis = Dissector {
            child_scopes: child_scopes.clone(),
            observer: tcp_observer(
                &child_scopes,
                Limits {
                    segments: 1,
                    ..Limits::default()
                },
            ),
            ..Dissector::default()
        };
        dis.decode(&tcp(40000, 80, 100, 0x02, b""));
        let mut first = b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n".to_vec();
        first.extend(h2_frame(1, 0x4, 1, &[0x82]));
        dis.decode(&tcp(40000, 80, 110, 0x18, &first));
        let resumed = dis.decode(&tcp(40000, 80, 1000, 0x18, b"dropped"));
        assert_eq!(resumed.proto, "TCP");
        assert_eq!(resumed.layers.len(), 2);
        assert!(resumed.extra.is_empty());
    }

    #[test]
    fn reassembly_gap_without_held_data_keeps_the_packet_tag() {
        use fictionet::stdlib::network::observer::Limits;
        let child_scopes = ScopeSource::default();
        let mut dis = Dissector {
            child_scopes: child_scopes.clone(),
            observer: tcp_observer(
                &child_scopes,
                Limits {
                    buffered: 0,
                    ..Limits::default()
                },
            ),
            ..Dissector::default()
        };
        dis.decode(&tcp(40000, 80, 100, 0x02, b""));
        let gap = dis.decode(&tcp(40000, 80, 110, 0x18, b"dropped"));
        assert!(gap.tags.contains(&"gap"));
        let request = dis.decode(&tcp(40000, 80, 101, 0x18, b"GET / HTTP/1.1\r\n\r\n"));
        assert_eq!(request.info, "GET / HTTP/1.1");
        assert_eq!(request.layers.last().unwrap().buf, 0);
    }

    fn h2_frame(kind: u8, flags: u8, stream: u32, payload: &[u8]) -> Vec<u8> {
        let len = payload.len() as u32;
        let mut f = vec![(len >> 16) as u8, (len >> 8) as u8, len as u8, kind, flags];
        f.extend_from_slice(&stream.to_be_bytes());
        f.extend_from_slice(payload);
        f
    }

    /// Bytes after a UDP datagram's length are not part of it.
    #[test]
    fn udp_bytes_past_the_length_are_ignored() {
        let mut q = vec![0x12, 0x34, 0x01, 0x00, 0, 1, 0, 0, 0, 0, 0, 0];
        q.extend_from_slice(b"\x07example\x04test\x00\x00\x01\x00\x01");
        let mut udp = vec![0xc0, 0x00, 0, 53, 0, 8, 0, 0];
        udp.extend_from_slice(&q);
        let d = Dissector::default().decode(&ipv4(17, [10, 0, 0, 2], [10, 0, 0, 1], &udp));
        assert_eq!(d.proto, "UDP");
        assert_eq!(d.info, "49152 → 53 Len=0");
    }

    fn udp4(src: ([u8; 4], u16), dst: ([u8; 4], u16), payload: &[u8]) -> Vec<u8> {
        let mut u = src.1.to_be_bytes().to_vec();
        u.extend(dst.1.to_be_bytes());
        u.extend(((8 + payload.len()) as u16).to_be_bytes());
        u.extend([0, 0]);
        u.extend_from_slice(payload);
        ipv4(17, src.0, dst.0, &u)
    }

    /// What a protocol made for UDP conversations saw: each datagram's
    /// direction and length.
    type Datagrams = Arc<std::sync::Mutex<Vec<(bool, usize)>>>;

    struct Count(Datagrams);

    impl Protocol for Count {
        fn data(&mut self, _: bool, _: &[u8], _: Place, _: &mut Decoded) {}
        fn waiting(&self, _: bool) -> bool {
            false
        }
        fn lost(&mut self, _: bool) {}
        fn datagram(&mut self, reverse: bool, bytes: &[u8], _: Place, _: &mut Decoded) {
            self.0.lock().unwrap().push((reverse, bytes.len()));
        }
    }

    /// Datagrams between two endpoints are one conversation, both ways: the
    /// protocol is chosen once and keeps getting them, empty ones included.
    #[test]
    fn a_udp_conversation_lasts_across_datagrams() {
        let seen = Datagrams::default();
        let opened = Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let mut registry = Registry::new();
        let (s, o) = (seen.clone(), opened.clone());
        registry.register_protocol(
            "count",
            |s| {
                if s.transport == fictionet::stdlib::network::Transport::Udp {
                    Match::Yes
                } else {
                    Match::No
                }
            },
            move |_, _| {
                o.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                Box::new(Count(s.clone()))
            },
        );
        let mut dis = Dissector::with_registry(registry);
        let (client, server) = (([10, 0, 0, 2], 49152), ([10, 0, 0, 1], 53));
        dis.decode(&udp4(client, server, b"query"));
        dis.decode(&udp4(server, client, b"answer"));
        dis.decode(&udp4(client, server, b""));
        assert_eq!(*seen.lock().unwrap(), [(false, 5), (true, 6), (false, 0)]);
        assert_eq!(opened.load(std::sync::atomic::Ordering::SeqCst), 1);
    }

    /// At most 256 UDP conversations are kept. Past that, the one seen
    /// longest ago is forgotten, and a datagram for it starts it again.
    #[test]
    fn udp_conversations_are_bounded() {
        let mut q = vec![0x12, 0x34, 0x01, 0x00, 0, 1, 0, 0, 0, 0, 0, 0];
        q.extend_from_slice(b"\x07example\x04test\x00\x00\x01\x00\x01");
        let mut dis = Dissector::default();
        let server = ([10, 0, 0, 1], 53);
        assert_eq!(
            dis.decode(&udp4(([10, 0, 0, 2], 999), server, &q)).proto,
            "DNS"
        );
        for port in 0..300 {
            let d = dis.decode(&udp4(([10, 0, 0, 2], 1000 + port), server, &q));
            assert_eq!(d.proto, "DNS");
            assert!(dis.udp.len() <= UDP_CONVERSATIONS);
        }
        assert_eq!(dis.udp.len(), UDP_CONVERSATIONS);
        assert!(!dis.udp.keys().any(|(_, low, _)| low.port() == 999));
        assert_eq!(
            dis.decode(&udp4(([10, 0, 0, 2], 999), server, &q)).proto,
            "DNS"
        );
    }

    /// The end of the capture decodes what was held past a hole, after the
    /// gap resets the decoders, and ends what was open. The dissector then
    /// starts over.
    #[test]
    fn finishing_the_capture_decodes_what_was_held_past_a_hole() {
        let mut dis = Dissector::default();
        dis.decode(&tcp(40000, 80, 100, 0x02, b""));
        let held = dis.decode(&tcp(40000, 80, 111, 0x18, b"GET /after HTTP/1.1\r\n\r\n"));
        assert_eq!(held.proto, "TCP");
        let end = dis.finish();
        assert_eq!(end.info, "GET /after HTTP/1.1");
        assert!(dis.connections.is_empty());
        let again = dis.decode(&tcp(40000, 80, 101, 0x18, b"GET / HTTP/1.1\r\n\r\n"));
        assert_eq!(again.info, "GET / HTTP/1.1");
    }

    /// The end of the capture is no packet, so what it decodes cannot point
    /// into one: bytes held from the last packet decoded come with the end
    /// as a buffer of their own.
    #[test]
    fn held_bytes_decoded_at_the_end_bring_their_own_buffer() {
        let mut dis = Dissector::default();
        dis.decode(&tcp(40000, 80, 100, 0x02, b""));
        let request = b"GET /after HTTP/1.1\r\n\r\n";
        dis.decode(&tcp(40000, 80, 111, 0x18, request));
        let end = dis.finish();
        let http = end
            .layers
            .iter()
            .find(|l| l.name == "Hypertext Transfer Protocol")
            .unwrap();
        assert_ne!(http.buf, 0, "{http:?}");
        assert_eq!(end.extra[http.buf - 1].1, request);
    }

    /// A decoder that reads its message to the end of the stream, as a
    /// user may register one: it completes only at the end.
    struct UntilClose;
    impl fictionet::stdlib::codec::Decode for UntilClose {
        type Item = ();
        type Error = std::convert::Infallible;
        const NAME: &'static str = "Until close";
        fn capacity(&self) -> usize {
            256
        }
        fn decode(
            &mut self,
            input: &[u8],
            eof: bool,
        ) -> Result<fictionet::stdlib::codec::Step<()>, Self::Error> {
            use fictionet::stdlib::codec::Step;
            Ok(match (eof, input.len()) {
                (false, _) => Step::Need,
                (true, 0) => Step::End,
                (true, n) => Step::Item((), n),
            })
        }
    }
    impl Present for UntilClose {
        fn summary(_: &()) -> String {
            "to the close".into()
        }
        fn fields(_: &(), bytes: &[u8], layer: &mut Layer) {
            layer.field("Message", bytes.len().to_string(), (0, bytes.len()));
        }
    }

    /// A message a FIN completes, in a packet after the one its bytes came
    /// in, gets a buffer of its own: its ranges never point into the FIN's
    /// packet at the offsets the bytes had in theirs.
    #[test]
    fn a_message_the_fin_completes_brings_its_own_buffer() {
        let mut registry = Registry::new();
        registry.register(
            "until-close",
            |s| {
                if s.ports.0 == 9000 || s.ports.1 == 9000 {
                    Match::Yes
                } else {
                    Match::No
                }
            },
            |_| [UntilClose, UntilClose],
        );
        let mut dis = Dissector::with_registry(registry);
        dis.decode(&tcp(40000, 9000, 100, 0x02, b""));
        let open = dis.decode(&tcp(40000, 9000, 101, 0x18, b"hello"));
        assert!(!has_layer(&open, "Until close"));
        let fin = dis.decode(&tcp(40000, 9000, 106, 0x11, b""));
        let layer = fin.layers.iter().find(|l| l.name == "Until close").unwrap();
        assert_ne!(layer.buf, 0, "{layer:?}");
        assert_eq!(fin.extra[layer.buf - 1].1, b"hello");
    }

    /// Streams that look like TLS, HTTP/2, HTTP/1.1 and DNS, then turn to
    /// noise, cut at random, out of order, over many connections: the
    /// decoder never panics, whatever the agent sends.
    #[test]
    fn hostile_streams_are_not_a_panic() {
        let mut state = 0x2545_f491_4f6c_dd1du64;
        let mut rand = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let starts: [&[u8]; 6] = [
            &[
                0x16, 0x03, 0x01, 0x00, 0x40, 0x01, 0x00, 0x00, 0x3c, 0x03, 0x03,
            ],
            b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n",
            &[
                0x00, 0x00, 0x05, 0x01, 0x2d, 0x00, 0x00, 0x00, 0x01, 0x08, 0x00, 0x00, 0x00, 0x05,
                0xff, 0xff,
            ],
            b"GET / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\nffffffff\r\n",
            b"HTTP/1.1 200 OK\r\ncontent-length: 99999999999\r\n\r\n",
            &[0x17, 0x03, 0x03, 0x40, 0x00],
        ];
        let mut dis = Dissector::default();
        for round in 0..4000 {
            let port = 1000 + (rand() % 700) as u16;
            let dport = [443, 80, 53, 8080][(rand() % 4) as usize];
            let mut payload = starts[(rand() % 6) as usize].to_vec();
            for _ in 0..(rand() % 200) {
                payload.push(rand() as u8);
            }
            let flags = [0x02, 0x10, 0x18, 0x11, 0x04][(rand() % 5) as usize];
            let seq = if round % 3 == 0 {
                rand() as u32
            } else {
                1000 + (rand() % 3000) as u32
            };
            let packet = tcp(port, dport, seq, flags, &payload);
            let mut packet = packet;
            if round % 7 == 0 {
                let cut = (rand() as usize) % packet.len();
                packet.truncate(cut.max(1));
            }
            let _ = dis.decode(&packet);
        }
    }

    /// The detail JSON, written the plain way: one object at a time, as
    /// strings joined together.
    fn detail_by_objects(d: &Decoded, packet: &[u8]) -> (String, String) {
        use super::json::Object;
        let layers = json::array(d.layers.iter().map(|l| {
            let fields = json::array(l.fields.iter().map(|f| {
                let o = Object::new().str("name", &f.name).str("value", &f.value);
                match f.range {
                    Some((a, b)) => o.raw("range", &format!("[{a},{b}]")),
                    None => o,
                }
                .done()
            }));
            Object::new()
                .str("name", &l.name)
                .str("summary", &l.summary)
                .num("buf", l.buf)
                .raw("range", &format!("[{},{}]", l.range.0, l.range.1))
                .raw("fields", &fields)
                .done()
        }));
        let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
        let first = Object::new()
            .str("name", "Packet")
            .str("hex", &hex(packet))
            .done();
        let rest = d
            .extra
            .iter()
            .map(|(name, b)| Object::new().str("name", name).str("hex", &hex(b)).done());
        (layers, json::array(std::iter::once(first).chain(rest)))
    }

    /// The direct writers give exactly what the plain way gives, for
    /// HTTP, DNS, odd names and values, and streams of noise.
    #[test]
    fn detail_writers_match_the_plain_json() {
        let mut packets = vec![
            tcp(40000, 80, 100, 0x02, b""),
            tcp(
                40000,
                80,
                101,
                0x18,
                b"GET /a\"b\\c\x01</script> HTTP/1.1\r\nhost: x\r\n\r\n",
            ),
            tcp_back(700, 0x18, b"HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok"),
            tcp(40001, 9000, 5, 0x18, &[0xff; 1460]),
        ];
        let mut q = vec![0x12, 0x34, 0x01, 0x00, 0, 1, 0, 0, 0, 0, 0, 0];
        q.extend_from_slice(b"\x07example\x04test\x00\x00\x01\x00\x01");
        let mut udp = vec![0xc0, 0x00, 0, 53, 0, (8 + q.len()) as u8, 0, 0];
        udp.extend_from_slice(&q);
        packets.push(ipv4(17, [10, 0, 0, 2], [10, 0, 0, 1], &udp));
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        for _ in 0..300 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let payload: Vec<u8> = (0..(state % 300))
                .map(|i| (state >> (i % 56)) as u8)
                .collect();
            packets.push(tcp(
                1000 + (state % 50) as u16,
                [443, 80, 53][(state % 3) as usize],
                state as u32,
                0x18,
                &payload,
            ));
        }
        let mut dis = Dissector::default();
        for p in &packets {
            let d = dis.decode(p);
            let (layers, buffers) = detail_by_objects(&d, p);
            assert_eq!(d.layers_json(), layers);
            let mut out = String::new();
            d.write_buffers(&mut out, p);
            assert_eq!(out, buffers);
        }
    }

    #[test]
    fn garbage_is_not_a_panic() {
        let mut dis = Dissector::default();
        for len in 0..80 {
            for fill in [0u8, 0x45, 0x60, 0xff] {
                let mut p = vec![fill; len];
                if let Some(b) = p.first_mut() {
                    *b = if len % 2 == 0 { 0x45 } else { 0x60 };
                }
                let _ = dis.decode(&p);
            }
        }
    }
}
