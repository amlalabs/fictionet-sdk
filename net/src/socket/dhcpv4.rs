//! A `DHCPv4` client socket in the shape of smoltcp 0.14's `socket::dhcpv4`.
//!
//! Underneath is Fictionet's formally verified `DHCPv4` client state machine
//! (`fictionet_engine_dhcp::Client`, verified against RFC 2131, RFC 2132,
//! and RFC 6842 in `engines/dhcp/verification`). This module wraps that
//! pure state machine with smoltcp-compatible types (`Socket`, `Config`,
//! `Event::Configured`, `Event::Deconfigured`, `RetryConfig`, `ServerInfo`),
//! RFC 2131/2132 wire serialization for outgoing BOOTREQUEST messages, and
//! [`core::task::Waker`] notification strictly at the `net` layer.
//!
//! The socket is an application on the stack's ordinary UDP: the socket
//! set keeps a UDP socket for it, bound to the 'DHCP client' port on every
//! address, and its messages go out and its replies come in there through
//! IP and UDP like any other datagram. While the client acquires its
//! address (INIT, SELECTING, REQUESTING, INIT-REBOOT, REBOOTING) that
//! binding may send from 0.0.0.0 to the limited broadcast address (RFC
//! 1122 section 3.2.1.3 (a), RFC 2131 section 4.1) and takes a unicast to
//! the address offered to it (`fictionet_layer_udp::Bootstrap`). The lease
//! is the application's to apply, as with smoltcp: it comes as
//! [`Event::Configured`] and [`Event::Deconfigured`].
//!
//! Zero `unsafe` code; `#![no_std]` + `alloc` (gated by `socket-dhcpv4`).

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

use alloc::boxed::Box;
use alloc::vec::Vec;
use core::ops::Deref;
#[cfg(feature = "async")]
use core::task::Waker;

use fictionet_core::{ChaCha20, Generator, Stream};
use fictionet_engine_dhcp::{
    Arenas, Client, ClientConfig, ClientId, Command, Configuration, Duration as DhcpDuration,
    Entropy, HostContext, MAX_SEND, Memory, Notice, Output, Parameter, Phase, ProbeResult,
    Received, Send as DhcpSend, SendType, Span, XidPolicy, layout, request_list_sound, sound,
};
use fictionet_proto_dhcp::dhcp;

#[cfg(feature = "async")]
use crate::socket::WakerRegistration;
use crate::time::{Duration, Instant};
use crate::wire::{HardwareAddress, IpAddress, IpEndpoint, Ipv4Address, Ipv4Cidr};

/// Standard DHCP server UDP port (RFC 2131 §4.1).
pub const DHCP_SERVER_PORT: u16 = 67;

/// Standard DHCP client UDP port (RFC 2131 §4.1).
pub const DHCP_CLIENT_PORT: u16 = 68;

/// Maximum number of DNS servers recorded in [`Config`], matching smoltcp's
/// `DHCP_MAX_DNS_SERVER_COUNT`.
pub const DHCP_MAX_DNS_SERVER_COUNT: usize = 3;

const DEFAULT_PARAMETER_REQUEST_LIST: &[u8] = &[
    1, // Subnet Mask
    3, // Router
    6, // Domain Name Server
];

/// The octets of the longest message the client takes.
pub(crate) const MAX_PACKET_SIZE: usize = 1500;
/// The octets of the longest message the client sends.
pub(crate) const MAX_OUTGOING_SIZE: usize = 576;
const FALLBACK_MAC: [u8; 6] = [0x02, 0x00, 0x00, 0x00, 0x00, 0x01];

/// An outgoing `DHCPv4` option (RFC 2132), as smoltcp's `wire::DhcpOption`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DhcpOption<'a> {
    /// The option code (1..=254).
    pub kind: u8,
    /// The raw option payload octets.
    pub data: &'a [u8],
}

/// Information on how to reach a DHCP server.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ServerInfo {
    /// IP address to use as destination in outgoing packets.
    pub address: Ipv4Address,
    /// Server identifier (Option 54). Usually equal to `address`, but may
    /// differ when a DHCP relay is present.
    pub identifier: Ipv4Address,
}

/// Up to [`DHCP_MAX_DNS_SERVER_COUNT`] DNS server addresses, stored inline
/// without heap allocation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DnsServers {
    len: usize,
    addrs: [Ipv4Address; DHCP_MAX_DNS_SERVER_COUNT],
}

impl DnsServers {
    /// An empty list of DNS servers.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            len: 0,
            addrs: [Ipv4Address::UNSPECIFIED; DHCP_MAX_DNS_SERVER_COUNT],
        }
    }

    /// Appends `addr` if space remains.
    ///
    /// # Errors
    ///
    /// Returns `Err(addr)` when [`DHCP_MAX_DNS_SERVER_COUNT`] servers are already stored.
    #[allow(clippy::indexing_slicing)]
    pub const fn push(&mut self, addr: Ipv4Address) -> Result<(), Ipv4Address> {
        if self.len >= DHCP_MAX_DNS_SERVER_COUNT {
            return Err(addr);
        }
        self.addrs[self.len] = addr;
        self.len = self.len.saturating_add(1);
        Ok(())
    }

    /// The stored DNS server addresses as a slice.
    #[must_use]
    pub fn as_slice(&self) -> &[Ipv4Address] {
        let len = self.len.min(self.addrs.len());
        self.addrs.get(..len).unwrap_or(&[])
    }
}

impl Default for DnsServers {
    fn default() -> Self {
        Self::new()
    }
}

impl Deref for DnsServers {
    type Target = [Ipv4Address];

    fn deref(&self) -> &[Ipv4Address] {
        self.as_slice()
    }
}

/// IPv4 configuration data provided by the DHCP server.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Config<'a> {
    /// Information on how to reach the DHCP server that responded.
    pub server: ServerInfo,
    /// Assigned IPv4 address and prefix length.
    pub address: Ipv4Cidr,
    /// Default gateway (Option 3), if provided.
    pub router: Option<Ipv4Address>,
    /// DNS servers (Option 6).
    pub dns_servers: DnsServers,
    /// Raw received DHCPACK bytes, if a receive packet buffer was provided
    /// via [`Socket::set_receive_packet_buffer`] and large enough to hold it.
    pub packet: Option<&'a [u8]>,
}

/// Return value for [`Socket::poll`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Event<'a> {
    /// Configuration has been lost (lease expired, NAK received, or socket reset).
    Deconfigured,
    /// Configuration has been newly acquired or updated.
    Configured(Config<'a>),
}

/// Timeout and retry configuration (smoltcp-compatible).
///
/// Note: retransmission backoff and renewal timing are governed by the
/// formally verified RFC 2131 §4.1 and §4.4.5 schedules inside
/// `fictionet_engine_dhcp::Client`; `request_retries` configures the
/// client's REQUEST retry budget before returning to `INIT`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub struct RetryConfig {
    /// Discovery timeout setting (kept for smoltcp API compatibility).
    pub discover_timeout: Duration,
    /// Initial REQUEST timeout setting (kept for smoltcp API compatibility).
    pub initial_request_timeout: Duration,
    /// Number of REQUEST attempts before returning to `INIT`.
    pub request_retries: u16,
    /// Minimum renewal retry interval setting (RFC 2131 §4.4.5 fixes 60 s).
    pub min_renew_timeout: Duration,
    /// Maximum renewal retry interval setting (kept for smoltcp API compatibility).
    pub max_renew_timeout: Duration,
}

impl Default for RetryConfig {
    fn default() -> Self {
        Self {
            discover_timeout: Duration::from_secs(10),
            initial_request_timeout: Duration::from_secs(5),
            request_retries: 5,
            min_renew_timeout: Duration::from_secs(60),
            max_renew_timeout: Duration::MAX,
        }
    }
}

/// Fixed-capacity inline packet buffer for `Received<PacketBuf>` (zero
/// per-packet heap allocation).
#[derive(Clone, Debug)]
struct PacketBuf {
    bytes: [u8; MAX_PACKET_SIZE],
    len: usize,
}

impl PacketBuf {
    fn from_slice(data: &[u8]) -> Option<Self> {
        if data.len() > MAX_PACKET_SIZE {
            return None;
        }
        let mut bytes = [0u8; MAX_PACKET_SIZE];
        let len = crate::storage::copy_prefix(&mut bytes, data);
        Some(Self { bytes, len })
    }
}

impl AsRef<[u8]> for PacketBuf {
    fn as_ref(&self) -> &[u8] {
        let len = self.len.min(self.bytes.len());
        self.bytes.get(..len).unwrap_or(&[])
    }
}

/// The client's entropy: `ChaCha20` under a key drawn for this boot from
/// the interface's DHCP stream, block `index` for draw `index`, so every
/// draw is a function of the key and the engine's draw index alone. The
/// key is secret: it is neither `Clone` nor `Copy`, and debug output
/// leaves it out.
struct KeyEntropy([u8; 32]);

impl core::fmt::Debug for KeyEntropy {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("KeyEntropy").finish_non_exhaustive()
    }
}

impl KeyEntropy {
    /// The eight little-endian words of block `index`.
    fn words(&self, index: u64) -> [u64; 8] {
        let block = ChaCha20.block(&self.0, index);
        let mut words = [0; 8];
        for (word, bytes) in words.iter_mut().zip(block.as_chunks::<8>().0) {
            *word = u64::from_le_bytes(*bytes);
        }
        words
    }
}

impl Entropy for KeyEntropy {
    fn word(&self, index: u64) -> u32 {
        self.words(index).first().copied().unwrap_or(0) as u32
    }

    /// Uniform in `[0, upper]`: the first word of the block at or above
    /// the incomplete range, by rejection.
    fn bounded(&self, index: u64, upper: u64) -> u64 {
        let words = self.words(index);
        let first = words.first().copied().unwrap_or(0);
        if upper == u64::MAX {
            return first;
        }
        let bound = upper.saturating_add(1);
        let Some(threshold) = bound.wrapping_neg().checked_rem(bound) else {
            return 0;
        };
        let fallback = words.last().copied().unwrap_or(first);
        let chosen = words
            .into_iter()
            .find(|word| *word >= threshold)
            .unwrap_or(fallback);
        chosen.checked_rem(bound).unwrap_or(0)
    }
}

/// Stored configuration values (lifetime-free so `poll()` can borrow
/// `receive_packet_buffer` alongside them).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct StoredConfig {
    server: ServerInfo,
    address: Ipv4Cidr,
    router: Option<Ipv4Address>,
    dns_servers: DnsServers,
}

/// A datagram the client has to send: its addresses and server port (it
/// goes from the client port, its UDP socket's), and the
/// length of its encoding. One to the limited broadcast address goes in a
/// link-layer broadcast (RFC 1122 section 3.3.6), as IP sends any.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Outgoing {
    pub source: Ipv4Address,
    pub destination: Ipv4Address,
    pub remote_port: u16,
    pub length: usize,
}

/// Whether `send` is a message of an exchange the client is in: a
/// DHCPDISCOVER, DHCPREQUEST or DHCPINFORM, which the client sends again
/// until it is answered (RFC 2131 section 4.1). DHCPDECLINE and DHCPRELEASE
/// are sent once and answered by no one (sections 4.4.1 and 4.4.6).
const fn is_exchange(send: &DhcpSend) -> bool {
    matches!(
        send.kind,
        SendType::Discover | SendType::Request | SendType::Inform
    )
}

/// Fixed-capacity ring of pending outgoing DHCP sends drained from the engine.
#[derive(Debug)]
struct PendingSends {
    items: [Option<DhcpSend>; 4],
    head: usize,
    len: usize,
    /// The first send waits for the link to resolve its next hop; set by
    /// [`Socket::wait_for_link`], cleared when the first send changes.
    waiting: bool,
}

impl PendingSends {
    const fn new() -> Self {
        Self {
            items: [None; 4],
            head: 0,
            len: 0,
            waiting: false,
        }
    }

    /// Wraps a ring index into the four-slot array `0..4`.
    const fn slot(index: usize) -> usize {
        index & 3
    }

    /// Queues `send`. A message of an exchange retires the exchange
    /// messages still queued: the engine has moved on, to a new exchange
    /// or phase (a renewal to the rebinding broadcast at T2, RFC 2131
    /// section 4.4.5) or to its next transmission of the same one, and
    /// only its latest message is sent.
    fn push(&mut self, send: DhcpSend) {
        if is_exchange(&send) {
            self.retire(is_exchange);
        }
        if self.len == 0 {
            self.waiting = false;
        }
        if self.len >= self.items.len() {
            // Overwrite oldest unsent message so fresh retransmissions go out.
            let head = Self::slot(self.head);
            if let Some(slot) = self.items.get_mut(head) {
                *slot = Some(send);
            }
            self.head = Self::slot(head.wrapping_add(1));
        } else {
            let idx = Self::slot(self.head.wrapping_add(self.len));
            if let Some(slot) = self.items.get_mut(idx) {
                *slot = Some(send);
            }
            self.len = self.len.saturating_add(1);
        }
    }

    fn front(&self) -> Option<DhcpSend> {
        if self.len == 0 {
            return None;
        }
        self.items.get(Self::slot(self.head)).copied().flatten()
    }

    fn pop(&mut self) -> Option<DhcpSend> {
        if self.len == 0 {
            return None;
        }
        let head = Self::slot(self.head);
        let item = self.items.get_mut(head).and_then(Option::take);
        self.head = Self::slot(head.wrapping_add(1));
        self.len = self.len.saturating_sub(1);
        self.waiting = false;
        item
    }

    /// Drops the queued sends `stale` picks, keeping the others in order.
    fn retire(&mut self, stale: impl Fn(&DhcpSend) -> bool) {
        let mut kept = [None; 4];
        let mut count = 0usize;
        let mut first_kept = true;
        let limit = self.len.min(self.items.len());
        let mut at = 0usize;
        while at < limit {
            let idx = Self::slot(self.head.wrapping_add(at));
            if let Some(send) = self.items.get_mut(idx).and_then(Option::take) {
                if stale(&send) {
                    first_kept &= at != 0;
                } else if let Some(dst) = kept.get_mut(count) {
                    *dst = Some(send);
                    count = count.saturating_add(1);
                }
            }
            at = at.saturating_add(1);
        }
        if !first_kept {
            self.waiting = false;
        }
        self.items = kept;
        self.head = 0;
        self.len = count;
    }

    const fn is_empty(&self) -> bool {
        self.len == 0
    }
}

/// Number of output queue slots given to `fictionet_engine_dhcp::Client`.
const ENGINE_OUT: usize = 8;

/// The engine's arenas: the parameter request list and the scratch buffer are
/// pre-allocated when the socket is built; defaults and vendor classes are
/// empty.
struct DhcpMemory;

impl Memory for DhcpMemory {
    type Values = Vec<u8>;
    type Defaults = [Parameter; 0];
    type Vendors = [Span; 0];
    type Scratch = Vec<u8>;
}

/// Out-of-line DHCP engine state and pending transmit ring, keeping
/// `dhcpv4::Socket` compact inside `SocketSet`'s `SocketStorage` enum.
struct DhcpClient {
    engine: Client<PacketBuf, DhcpMemory, 2, ENGINE_OUT>,
    /// The entropy of this boot.
    entropy: KeyEntropy,
    pending_sends: PendingSends,
    /// The message handed to the UDP socket and not yet known to be sent:
    /// the address it goes from, when it is a message of an exchange.
    in_socket: Option<u32>,
    /// The engine has moved on from the exchange message in the UDP socket
    /// (a newer one, or its address stopped): it is not to be sent.
    superseded: bool,
}

/// Pre-allocated storage for [`DhcpClient`]: starts `Idle` holding the arena
/// buffers and transitions in place to `Booted` on first poll without
/// allocating.
#[allow(
    clippy::large_enum_variant,
    reason = "always stored inside Box<DhcpState> so boot transitions in place without allocating"
)]
enum DhcpState {
    Idle { values: Vec<u8>, scratch: Vec<u8> },
    Booted(DhcpClient),
}

/// A `DHCPv4` client socket backed by Fictionet's formally verified
/// `fictionet_engine_dhcp::Client`.
///
/// Query configuration changes with [`Socket::poll`] after `Interface::poll`
/// and apply [`Event::Configured`] / [`Event::Deconfigured`] to the interface.
pub struct Socket<'a> {
    state: Box<DhcpState>,
    /// Origin timestamp (in milliseconds) corresponding to `client.now() == 0`.
    base_ms: Option<i64>,
    /// Current bound configuration, if any.
    configured: Option<StoredConfig>,
    /// True whenever `poll()` should emit a new `Event`.
    config_changed: bool,
    /// Source IP of the datagram that gave the lease the engine is checking
    /// or bound to (for `ServerInfo::address`).
    last_server_src: Option<Ipv4Address>,
    /// Source IP of the datagram the engine is reading now.
    arriving_src: Option<Ipv4Address>,
    /// Pending probe address when `auto_probe` is disabled.
    pending_probe: Option<Ipv4Address>,
    /// Whether `Output::CheckAddress` is automatically answered `ProbeResult::Clear`.
    auto_probe: bool,
    /// Optional cap on requested lease duration.
    max_lease_duration: Option<Duration>,
    /// Retry configuration.
    retry_config: RetryConfig,
    /// Ignore DHCPNAK messages (non-RFC compatibility knob matching smoltcp).
    ignore_naks: bool,
    /// Destination UDP port for outgoing client messages (default 67).
    pub(crate) server_port: u16,
    /// Local UDP port for DHCP client messages (default 68).
    pub(crate) client_port: u16,
    /// Extra options appended to outgoing BOOTREQUEST messages.
    outgoing_options: &'a [DhcpOption<'a>],
    /// Custom Parameter Request List (Option 55).
    parameter_request_list: Option<&'a [u8]>,
    /// Optional caller-provided buffer holding the raw received DHCPACK bytes.
    receive_packet_buffer: Option<&'a mut [u8]>,
    /// Valid length currently stored in `receive_packet_buffer`.
    receive_packet_len: usize,
    /// Registered async waker (strictly inside `net/`).
    #[cfg(feature = "async")]
    waker: WakerRegistration,
}

impl core::fmt::Debug for Socket<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Socket")
            .field("phase", &self.phase())
            .field("configured", &self.configured)
            .field("config_changed", &self.config_changed)
            .field("server_port", &self.server_port)
            .field("client_port", &self.client_port)
            .finish_non_exhaustive()
    }
}

impl Default for Socket<'_> {
    fn default() -> Self {
        Self::new()
    }
}

impl<'a> Socket<'a> {
    /// Creates a new `DHCPv4` client socket and pre-allocates its engine
    /// arenas so polling never allocates.
    #[must_use]
    pub fn new() -> Self {
        let retry_config = RetryConfig {
            discover_timeout: Duration::from_secs(10),
            initial_request_timeout: Duration::from_secs(5),
            request_retries: 5,
            min_renew_timeout: Duration::from_secs(60),
            max_renew_timeout: Duration::MAX,
        };
        Self {
            state: Box::new(idle_state(None, retry_config.request_retries)),
            base_ms: None,
            configured: None,
            config_changed: true,
            last_server_src: None,
            arriving_src: None,
            pending_probe: None,
            auto_probe: true,
            max_lease_duration: None,
            retry_config,
            ignore_naks: false,
            server_port: DHCP_SERVER_PORT,
            client_port: DHCP_CLIENT_PORT,
            outgoing_options: &[],
            parameter_request_list: None,
            receive_packet_buffer: None,
            receive_packet_len: 0,
            #[cfg(feature = "async")]
            waker: WakerRegistration::new(),
        }
    }

    const fn client(&self) -> Option<&DhcpClient> {
        match &*self.state {
            DhcpState::Idle { .. } => None,
            DhcpState::Booted(client) => Some(client),
        }
    }

    const fn client_mut(&mut self) -> Option<&mut DhcpClient> {
        match &mut *self.state {
            DhcpState::Idle { .. } => None,
            DhcpState::Booted(client) => Some(client),
        }
    }

    /// Sets the retry/timeout configuration.
    pub const fn set_retry_config(&mut self, config: RetryConfig) {
        self.retry_config = config;
    }

    /// Returns the retry/timeout configuration.
    #[must_use]
    pub const fn get_retry_config(&self) -> RetryConfig {
        self.retry_config
    }

    /// Sets extra DHCP options appended to outgoing BOOTREQUEST packets.
    pub const fn set_outgoing_options(&mut self, options: &'a [DhcpOption<'a>]) {
        self.outgoing_options = options;
    }

    /// Sets the buffer into which the raw DHCPACK packet is copied upon bind.
    pub const fn set_receive_packet_buffer(&mut self, buffer: &'a mut [u8]) {
        self.receive_packet_buffer = Some(buffer);
        self.receive_packet_len = 0;
    }

    /// Sets the Parameter Request List (Option 55).
    ///
    /// Should contain at least `1` (Subnet Mask), `3` (Router), and `6` (DNS).
    /// If the engine rejects the given list (for example, it is empty, contains
    /// option `0` or `255`, contains only `51`/`58`/`59`, or does not fit in a
    /// 548-octet message; RFC 2132 section 9.8, RFC 2131 section 4.4.3), the
    /// socket falls back to the default list `[1, 3, 6]`.
    pub const fn set_parameter_request_list(&mut self, parameter_request_list: &'a [u8]) {
        self.parameter_request_list = Some(parameter_request_list);
    }

    /// Returns the configured maximum lease duration cap, if any.
    #[must_use]
    pub const fn max_lease_duration(&self) -> Option<Duration> {
        self.max_lease_duration
    }

    /// Sets the maximum lease duration requested from the DHCP server.
    pub const fn set_max_lease_duration(&mut self, max_lease_duration: Option<Duration>) {
        self.max_lease_duration = max_lease_duration;
    }

    /// Returns whether DHCPNAK messages are ignored.
    #[must_use]
    pub const fn ignore_naks(&self) -> bool {
        self.ignore_naks
    }

    /// Sets whether DHCPNAK messages are ignored.
    pub const fn set_ignore_naks(&mut self, ignore_naks: bool) {
        self.ignore_naks = ignore_naks;
    }

    /// Sets custom DHCP server and client UDP ports (defaults: 67 and 68).
    pub const fn set_ports(&mut self, server_port: u16, client_port: u16) {
        self.server_port = server_port;
        self.client_port = client_port;
    }

    /// Controls whether RFC 2131 §4.4.1 address probes (`Output::CheckAddress`)
    /// are automatically answered `ProbeResult::Clear` (default `true`).
    ///
    /// When set to `false`, the caller can inspect [`Socket::pending_probe`] and
    /// report the ARP probe outcome via [`Socket::report_probe`].
    pub const fn set_auto_probe(&mut self, enabled: bool) {
        self.auto_probe = enabled;
    }

    /// Returns the candidate address currently awaiting an RFC 2131 §4.4.1 ARP
    /// probe, if `auto_probe` is `false`.
    #[must_use]
    pub const fn pending_probe(&self) -> Option<Ipv4Address> {
        self.pending_probe
    }

    /// Reports the result of an RFC 2131 §4.4.1 ARP probe for `address`.
    pub fn report_probe(&mut self, address: Ipv4Address, in_use: bool) {
        let result = if in_use {
            ProbeResult::InUse
        } else {
            ProbeResult::Clear
        };
        if self.pending_probe == Some(address) {
            self.pending_probe = None;
        }
        if let Some(client) = self.client_mut() {
            let _ = client
                .engine
                .probe(&client.entropy, address.to_bits(), result);
            self.drain_engine();
        }
    }

    /// Returns the underlying verified engine's current RFC 2131 phase, or
    /// `None` before the first poll boots the client.
    #[must_use]
    pub fn phase(&self) -> Option<Phase> {
        self.client().map(|c| c.engine.phase())
    }

    /// Resets the `DHCPv4` client to initial discovery.
    ///
    /// If the socket was configured, [`Socket::poll`] will emit
    /// [`Event::Deconfigured`] and any registered waker is woken.
    pub fn reset(&mut self) {
        let was_configured = self.configured.take().is_some();
        self.receive_packet_len = 0;
        self.pending_probe = None;
        if matches!(&*self.state, DhcpState::Booted(_)) {
            *self.state = idle_state(self.max_lease_duration, self.retry_config.request_retries);
        }
        self.base_ms = None;
        if was_configured {
            self.mark_config_changed();
        }
    }

    /// Sends a `DHCPRELEASE` for the active lease (RFC 2131 §4.4.6) and marks
    /// the socket deconfigured.
    pub fn release(&mut self) {
        if let Some(client) = self.client_mut() {
            let _ = client.engine.command(&client.entropy, Command::Release);
            self.drain_engine();
        }
    }

    /// Queries the socket for configuration changes.
    ///
    /// Returns `Some(Event::Configured(_))` or `Some(Event::Deconfigured)` once
    /// per state transition, then `None` until the next change.
    pub fn poll(&mut self) -> Option<Event<'_>> {
        if !self.config_changed {
            return None;
        }
        self.config_changed = false;
        if let Some(cfg) = self.configured {
            let packet = self
                .receive_packet_buffer
                .as_deref()
                .filter(|_| self.receive_packet_len > 0)
                .and_then(|b| b.get(..self.receive_packet_len));
            Some(Event::Configured(Config {
                server: cfg.server,
                address: cfg.address,
                router: cfg.router,
                dns_servers: cfg.dns_servers,
                packet,
            }))
        } else {
            Some(Event::Deconfigured)
        }
    }

    /// Registers a [`Waker`] to be woken whenever [`Socket::poll`] has a new
    /// [`Event`] to report.
    ///
    /// Only one waker is stored; registering a new one overwrites any previous
    /// waker. Once woken, the caller must register again for subsequent events.
    #[cfg(feature = "async")]
    pub fn register_waker(&mut self, waker: &Waker) {
        self.waker.register(waker);
    }

    /// Returns when this socket next needs a poll, or `None` if idle forever.
    #[must_use]
    pub fn poll_at(&self) -> Option<Instant> {
        let Some(client) = self.client() else {
            return Some(Instant::ZERO);
        };
        if !client.pending_sends.is_empty() && !client.pending_sends.waiting {
            return Some(Instant::ZERO);
        }
        let base_ms = self.base_ms.unwrap_or(0);
        client
            .engine
            .wake()
            .map(|wake_ms| wake_instant(base_ms, wake_ms))
    }

    /// Returns whether this socket accepts an incoming IPv4 UDP datagram from
    /// `src` to `dst`.
    #[must_use]
    pub const fn accepts(&self, src: IpEndpoint, dst: IpEndpoint) -> bool {
        matches!(src.addr, IpAddress::Ipv4(_))
            && matches!(dst.addr, IpAddress::Ipv4(_))
            && src.port == self.server_port
            && dst.port == self.client_port
    }

    /// Processes an incoming UDP payload directed to this `DHCPv4` client.
    pub fn process(
        &mut self,
        now: Instant,
        hardware_addr: HardwareAddress,
        random: &mut Stream,
        src: IpEndpoint,
        dst: IpEndpoint,
        payload: &[u8],
    ) -> bool {
        if !self.accepts(src, dst) {
            return false;
        }
        self.ensure_booted(now, hardware_addr, random);
        self.advance_clock(now);

        let Some(buf) = PacketBuf::from_slice(payload) else {
            return false;
        };
        let Some(received) = Received::new(buf) else {
            return false;
        };
        if self.ignore_naks && received.reading().kind == dhcp::MessageType::Nak {
            return false;
        }

        if let IpAddress::Ipv4(src_ip) = src.addr {
            self.arriving_src = Some(src_ip);
        }

        if let Some(client) = self.client_mut() {
            let _ = client.engine.receive(&client.entropy, received);
        }
        self.drain_engine();
        self.arriving_src = None;
        true
    }

    /// Advances timers to `now` and, if an outgoing `DHCPv4` datagram is ready
    /// and encodes, invokes `emit(src_ip, dst_ip, src_port, dst_port, payload)`
    /// and returns `true`.
    ///
    /// Returns `false` without calling `emit` when no datagram is queued or
    /// when encoding fails.
    pub fn dispatch<F>(
        &mut self,
        now: Instant,
        hardware_addr: HardwareAddress,
        random: &mut Stream,
        emit: F,
    ) -> bool
    where
        F: FnOnce(Ipv4Address, Ipv4Address, u16, u16, &[u8]),
    {
        let mut wire = [0u8; MAX_OUTGOING_SIZE];
        self.dispatch_into(now, hardware_addr, random, &mut wire, emit)
    }

    fn dispatch_into<F>(
        &mut self,
        now: Instant,
        hardware_addr: HardwareAddress,
        random: &mut Stream,
        wire: &mut [u8],
        emit: F,
    ) -> bool
    where
        F: FnOnce(Ipv4Address, Ipv4Address, u16, u16, &[u8]),
    {
        self.ensure_booted(now, hardware_addr, random);
        self.advance_clock(now);
        self.drain_engine();

        let outgoing_options = self.outgoing_options;
        let Some(client) = self.client_mut() else {
            return false;
        };
        while let Some(outgoing) = client.pending_sends.pop() {
            let Some(len) = encode_send(
                &outgoing,
                client.engine.config(),
                client.engine.values(),
                outgoing_options,
                wire,
            ) else {
                continue;
            };
            let Some(payload) = wire.get(..len) else {
                continue;
            };
            let src_ip = Ipv4Address::from_bits(outgoing.source);
            let dst_ip = Ipv4Address::from_bits(outgoing.destination);
            emit(src_ip, dst_ip, self.client_port, self.server_port, payload);
            return true;
        }
        false
    }

    /// Advances timers and, if an outgoing `DHCPv4` datagram is ready and
    /// encodes, writes it into `wire` and says where it goes, leaving it queued
    /// until [`Self::sent`]. Any queued datagram that fails to encode is
    /// dropped without being emitted.
    pub(crate) fn next_outgoing(
        &mut self,
        now: Instant,
        hardware_addr: HardwareAddress,
        random: &mut Stream,
        wire: &mut [u8; MAX_OUTGOING_SIZE],
    ) -> Option<Outgoing> {
        self.next_outgoing_into(now, hardware_addr, random, wire)
    }

    fn next_outgoing_into(
        &mut self,
        now: Instant,
        hardware_addr: HardwareAddress,
        random: &mut Stream,
        wire: &mut [u8],
    ) -> Option<Outgoing> {
        self.ensure_booted(now, hardware_addr, random);
        self.advance_clock(now);
        self.drain_engine();
        let outgoing_options = self.outgoing_options;
        let client = self.client_mut()?;
        while let Some(outgoing) = client.pending_sends.front() {
            let Some(length) = encode_send(
                &outgoing,
                client.engine.config(),
                client.engine.values(),
                outgoing_options,
                wire,
            ) else {
                let _ = client.pending_sends.pop();
                continue;
            };
            return Some(Outgoing {
                source: Ipv4Address::from_bits(outgoing.source),
                destination: Ipv4Address::from_bits(outgoing.destination),
                remote_port: self.server_port,
                length,
            });
        }
        None
    }

    /// Notes that the datagram [`Self::next_outgoing`] showed waits for
    /// room in the UDP socket, whose datagram waits for the link to resolve
    /// its next hop. Until the queue's first datagram changes,
    /// [`Self::poll_at`] asks for no poll for it: UDP's and the link's own
    /// retry wake brings the next one.
    pub(crate) const fn wait_for_link(&mut self) {
        if let Some(client) = self.client_mut() {
            client.pending_sends.waiting = true;
        }
    }

    /// Takes the datagram [`Self::next_outgoing`] showed off the queue: it
    /// is in the UDP socket.
    pub(crate) fn sent(&mut self) {
        if let Some(client) = self.client_mut()
            && let Some(send) = client.pending_sends.pop()
        {
            client.in_socket = if is_exchange(&send) {
                Some(send.source)
            } else {
                None
            };
            client.superseded = false;
        }
    }

    /// The UDP socket has sent what it was given.
    pub(crate) const fn socket_drained(&mut self) {
        if let Some(client) = self.client_mut() {
            client.in_socket = None;
            client.superseded = false;
        }
    }

    /// Whether the exchange message in the UDP socket is superseded, so the
    /// socket's queue is to be emptied; asking clears it.
    pub(crate) const fn take_superseded(&mut self) -> bool {
        let Some(client) = self.client_mut() else {
            return false;
        };
        let superseded = client.superseded;
        if superseded {
            client.in_socket = None;
            client.superseded = false;
        }
        superseded
    }

    /// Whether the client is acquiring its address (RFC 2131 Figure 5:
    /// INIT, SELECTING, REQUESTING, INIT-REBOOT and REBOOTING, or not yet
    /// started): its binding may then send from 0.0.0.0 and take a unicast
    /// to the address offered to it.
    pub(crate) fn acquiring(&self) -> bool {
        match self.client() {
            None => true,
            Some(c) => matches!(
                c.engine.phase(),
                Phase::Init
                    | Phase::Selecting
                    | Phase::Requesting
                    | Phase::InitReboot
                    | Phase::Rebooting
            ),
        }
    }

    #[allow(
        clippy::missing_const_for_fn,
        reason = "wakes WakerRegistration when the async feature is enabled"
    )]
    fn mark_config_changed(&mut self) {
        self.config_changed = true;
        #[cfg(feature = "async")]
        self.waker.wake();
    }

    fn ensure_booted(&mut self, now: Instant, hardware_addr: HardwareAddress, random: &mut Stream) {
        let DhcpState::Idle { values, scratch } = &mut *self.state else {
            return;
        };
        let requested_lease = requested_lease_of(self.max_lease_duration);
        let requested_prl = self
            .parameter_request_list
            .unwrap_or(DEFAULT_PARAMETER_REQUEST_LIST);
        let requested_cfg = build_client_config(
            hardware_addr,
            requested_prl.len(),
            requested_lease,
            self.retry_config.request_retries,
        );
        let (prl, config) = if requested_prl.len() <= values.capacity()
            && sound(&requested_cfg, ENGINE_OUT)
            && request_list_sound(requested_prl)
        {
            (requested_prl, requested_cfg)
        } else {
            (
                DEFAULT_PARAMETER_REQUEST_LIST,
                build_client_config(
                    hardware_addr,
                    DEFAULT_PARAMETER_REQUEST_LIST.len(),
                    requested_lease,
                    self.retry_config.request_retries,
                ),
            )
        };
        if prl.len() > values.capacity() || scratch.len() < layout(&config).scratch_bytes {
            return;
        }
        values.clear();
        values.extend_from_slice(prl);
        let arenas = Arenas {
            values: core::mem::take(values),
            defaults: [],
            vendors: [],
            scratch: core::mem::take(scratch),
        };
        let Some(mut engine) = Client::new(config, arenas) else {
            return;
        };
        // RFC 2131 section 4.1: "a different, random initial 'xid' each
        // time the client is rebooted": each boot draws a new key.
        let mut key = [0; 32];
        random.fill(&mut key);
        let entropy = KeyEntropy(key);
        let _ = engine.command(&entropy, Command::Boot(None));
        self.base_ms = Some(now.total_millis());
        *self.state = DhcpState::Booted(DhcpClient {
            engine,
            entropy,
            pending_sends: PendingSends::new(),
            in_socket: None,
            superseded: false,
        });
        self.drain_engine();
    }

    fn advance_clock(&mut self, now: Instant) {
        let Some(base_ms) = self.base_ms else {
            return;
        };
        let target_ms = now.total_millis().saturating_sub(base_ms).max(0) as u64;
        if let Some(client) = self.client_mut() {
            let current = client.engine.now();
            if target_ms > current {
                let _ = client
                    .engine
                    .tick(&client.entropy, target_ms.saturating_sub(current));
            }
        }
    }

    fn drain_engine(&mut self) {
        loop {
            let next = match self.client_mut() {
                Some(client) => client.engine.drain(&client.entropy),
                None => None,
            };
            let Some(output) = next else {
                break;
            };
            match output {
                Output::Send(send) => {
                    if let Some(client) = self.client_mut() {
                        // A message of an exchange supersedes the one the
                        // UDP socket still holds, as it does the queued
                        // ones.
                        if is_exchange(&send) & client.in_socket.is_some() {
                            client.superseded = true;
                        }
                        client.pending_sends.push(send);
                    }
                }
                Output::CheckAddress(addr) => {
                    // The datagram being read gave this lease.
                    if let Some(src) = self.arriving_src {
                        self.last_server_src = Some(src);
                    }
                    if self.auto_probe {
                        if let Some(client) = self.client_mut() {
                            let _ = client
                                .engine
                                .probe(&client.entropy, addr, ProbeResult::Clear);
                        }
                    } else {
                        self.pending_probe = Some(Ipv4Address::from_bits(addr));
                    }
                }
                Output::AnnounceAddress(_) => {}
                Output::Notice(notice) => match notice {
                    Notice::Initialized(cfg) => {
                        if let Some(src) = self.arriving_src {
                            self.last_server_src = Some(src);
                        }
                        self.apply_configuration(&cfg);
                    }
                    Notice::StopAddress(address) => {
                        // The exchange messages sent from the address the
                        // client stops using go with it (RFC 2131 section
                        // 4.4.5: when the lease expires the client "MUST
                        // immediately stop any other network processing").
                        if let Some(client) = self.client_mut() {
                            client
                                .pending_sends
                                .retire(|send| is_exchange(send) & (send.source == address));
                            if client.in_socket == Some(address) {
                                client.superseded = true;
                            }
                        }
                        if self.configured.take().is_some() {
                            self.receive_packet_len = 0;
                            self.mark_config_changed();
                        }
                    }
                    Notice::FailedAndRestarting
                    | Notice::DefaultsForInform(_)
                    | Notice::AddressChanged(_, _)
                    | Notice::VendorUnavailable => {}
                },
            }
        }
    }

    fn apply_configuration(&mut self, cfg: &Configuration<PacketBuf>) {
        let ip = Ipv4Address::from_bits(cfg.address);
        // The mask the engine judged the address under: a valid option 1,
        // else the address's unsubnetted mask (RFC 1122 section 3.2.2.9: a
        // host with no mask will "use an unsubnetted mask").
        let mut mask = fictionet_engine_dhcp::unsubnetted_mask(cfg.address);
        let mut router = None;
        let mut dns_servers = DnsServers::new();
        let mut server_id = self.last_server_src.unwrap_or(Ipv4Address::UNSPECIFIED);

        if let Some(src) = &cfg.source {
            let bytes = src.payload().as_ref();
            let overload = src.reading().overload;
            // Joined option values are never longer than the message.
            let mut opt_buf = [0u8; MAX_PACKET_SIZE];

            if let dhcp::Value::Held(n) = dhcp::option(bytes, overload, 1, &mut opt_buf)
                && let Some(slice) = opt_buf.get(..n)
                && dhcp::option_valid(1, slice)
                && let Some(octets) = crate::storage::copy_array::<4>(slice)
            {
                mask = u32::from_be_bytes(octets);
            }

            if let dhcp::Value::Held(n) = dhcp::option(bytes, overload, 3, &mut opt_buf)
                && let Some(slice) = opt_buf.get(..n)
                && let Some(octets) = crate::storage::copy_array::<4>(slice)
            {
                router = Some(Ipv4Address::from_octets(octets));
            }

            if let dhcp::Value::Held(n) = dhcp::option(bytes, overload, 6, &mut opt_buf)
                && let Some(slice) = opt_buf.get(..n)
            {
                for &octets in slice.as_chunks::<4>().0 {
                    if dns_servers.len >= DHCP_MAX_DNS_SERVER_COUNT {
                        break;
                    }
                    let server = Ipv4Address::from_octets(octets);
                    // Only a unicast address can be a query's destination
                    // (RFC 1122 section 3.2.1.3); smoltcp keeps only those.
                    if !(server.is_unspecified() | server.is_broadcast() | server.is_multicast()) {
                        let _ = dns_servers.push(server);
                    }
                }
            }

            if let dhcp::Value::Held(n) = dhcp::option(bytes, overload, 54, &mut opt_buf)
                && n == 4
                && let Some(slice) = opt_buf.get(..n)
                && let Some(octets) = crate::storage::copy_array::<4>(slice)
            {
                server_id = Ipv4Address::from_octets(octets);
            }

            if let Some(dst_buf) = self.receive_packet_buffer.as_deref_mut() {
                if bytes.len() <= dst_buf.len() {
                    self.receive_packet_len = crate::storage::copy_prefix(dst_buf, bytes);
                } else {
                    self.receive_packet_len = 0;
                }
            }
        }

        let stored = StoredConfig {
            server: ServerInfo {
                address: self.last_server_src.unwrap_or(server_id),
                identifier: server_id,
            },
            address: Ipv4Cidr::new(ip, mask.leading_ones() as u8),
            router,
            dns_servers,
        };

        let changed = self.configured != Some(stored);
        self.configured = Some(stored);
        if changed {
            self.mark_config_changed();
        }
    }
}

/// Converts an optional maximum lease duration into the engine's requested
/// lease option value, ignoring zero and `u32::MAX` (infinity).
fn requested_lease_of(max_lease_duration: Option<Duration>) -> Option<DhcpDuration> {
    max_lease_duration.and_then(|d| {
        let secs = u32::try_from(d.secs()).unwrap_or(u32::MAX);
        if secs == 0 || secs == u32::MAX {
            None
        } else {
            Some(DhcpDuration::Seconds(secs))
        }
    })
}

/// Pre-allocates idle engine arenas sized from `fictionet_engine_dhcp`:
/// `values` holds up to [`MAX_SEND`] octets (more than any parameter request
/// list the engine accepts) and `scratch` matches [`layout`].
fn idle_state(max_lease_duration: Option<Duration>, request_retries: u16) -> DhcpState {
    let default_cfg = build_client_config(
        HardwareAddress::Ip,
        DEFAULT_PARAMETER_REQUEST_LIST.len(),
        requested_lease_of(max_lease_duration),
        request_retries,
    );
    DhcpState::Idle {
        values: Vec::with_capacity(MAX_SEND),
        scratch: alloc::vec![0u8; layout(&default_cfg).scratch_bytes],
    }
}

/// Builds the engine [`ClientConfig`] for `hardware_addr`, a Parameter Request
/// List of `prl_len` octets, `requested_lease`, and `request_retries`.
fn build_client_config(
    hardware_addr: HardwareAddress,
    prl_len: usize,
    requested_lease: Option<DhcpDuration>,
    request_retries: u16,
) -> ClientConfig {
    let mac = match hardware_addr {
        HardwareAddress::Ethernet(a) => a.0,
        HardwareAddress::Ip => FALLBACK_MAC,
    };
    let mut chaddr = [0u8; 16];
    let _ = crate::storage::copy_prefix(&mut chaddr, &mac);
    ClientConfig {
        htype: 1,
        hlen: mac.len() as u8,
        chaddr,
        // Type 1 (Ethernet) and the MAC address, as smoltcp sends.
        client_id: ClientId::Hardware,
        prl: Some(Span {
            start: 0,
            length: prl_len,
        }),
        vendor_class: None,
        requested_ip: None,
        requested_lease,
        known_server: None,
        maximum_size: MAX_OUTGOING_SIZE as u16,
        can_receive_unconfigured_unicast: false,
        host: HostContext::STANDARD,
        acceptable_servers: None,
        required_offer_parameters: Span {
            start: 0,
            length: 0,
        },
        minimum_offer_lease: DhcpDuration::Seconds(1),
        collect_milliseconds: 0,
        request_attempts: u64::from(request_retries.max(1)),
        reboot_fallback: true,
        transaction_identifiers: XidPolicy::Random,
        retransmission_identifiers: XidPolicy::Reuse,
    }
}

/// Encodes an engine [`DhcpSend`] into `out` via `fictionet-engine-dhcp` and
/// `fictionet-proto-dhcp`, padded to the 300-octet BOOTP minimum.
///
/// Returns `None` when the message does not fit in `out`.
fn encode_send(
    send: &DhcpSend,
    cfg: &ClientConfig,
    values: &[u8],
    extra_options: &[DhcpOption<'_>],
    out: &mut [u8],
) -> Option<usize> {
    let mut w = send.start_encode(cfg, values, out)?;
    // RFC 2131 Table 5: DHCPDECLINE and DHCPRELEASE carry no options
    // beyond the engine's own ("All others: MUST NOT").
    let extra_options = if send.extras { extra_options } else { &[] };
    for opt in extra_options {
        if opt.kind != 0 && opt.kind != 255 && opt.kind != 52 && opt.kind != 53 {
            let _ = w.option(opt.kind, opt.data, out);
        }
    }
    w.finish(300, out).ok()
}

/// Converts an engine wake offset `wake_ms` relative to `base_ms` into a
/// saturated [`Instant`], never overflowing `i64` microseconds.
const fn wake_instant(base_ms: i64, wake_ms: u64) -> Instant {
    let offset = if wake_ms > i64::MAX as u64 {
        i64::MAX
    } else {
        wake_ms as i64
    };
    Instant::from_micros_const(base_ms.saturating_add(offset).saturating_mul(1000))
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

    fn any_send() -> DhcpSend {
        let kind = match kani::any::<u8>() & 7 {
            0 => SendType::Discover,
            1 => SendType::Request,
            2 => SendType::Inform,
            3 => SendType::Decline,
            _ => SendType::Release,
        };
        DhcpSend {
            kind,
            xid: kani::any(),
            secs: kani::any(),
            broadcast: kani::any(),
            ciaddr: kani::any(),
            server_id: None,
            requested_ip: None,
            lease_time: None,
            prl: fictionet_engine_dhcp::Prl::Omitted,
            extras: kani::any(),
            diagnostic: fictionet_engine_dhcp::Diagnostic::None,
            source: kani::any(),
            destination: kani::any(),
            link_broadcast: kani::any(),
        }
    }

    #[kani::proof]
    #[kani::unwind(6)]
    fn kani_dhcp_pending_sends_and_wake_instant_no_panic() {
        let base_ms: i64 = kani::any();
        let wake_ms: u64 = kani::any();
        let _ = wake_instant(base_ms, wake_ms);

        let mut q = PendingSends::new();
        q.head = kani::any();
        q.len = kani::any::<usize>() % 5;
        q.push(any_send());
        q.push(any_send());
        let _ = q.front();
        let target: u32 = kani::any();
        q.retire(|s| s.source == target);
        let _ = q.pop();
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
    use alloc::format;
    #[cfg(feature = "async")]
    use alloc::sync::Arc;
    use alloc::vec;
    use alloc::vec::Vec;
    #[cfg(feature = "async")]
    use core::sync::atomic::{AtomicUsize, Ordering};
    #[cfg(feature = "async")]
    use core::task::Waker;

    use super::*;
    use crate::iface::{Config as IfaceConfig, Interface, SocketSet, SocketStorage};
    use crate::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
    use crate::wire::EthernetAddress;

    /// A test key from the test number `seed`.
    fn key(seed: u64) -> [u8; 32] {
        let mut key = [0; 32];
        key[..8].copy_from_slice(&seed.to_le_bytes());
        key
    }

    /// The client's key is secret: its debug output does not show it.
    #[test]
    fn key_entropy_debug_does_not_show_the_key() {
        let text = format!("{:?}", KeyEntropy([0xa7; 32]));
        assert!(!text.contains("167"), "the key's octets in {text}");
    }

    // Frames as a server and the link carry them: the test's own plumbing.
    const ETH_HEADER_LEN: usize = 14;
    const IPV4_HEADER_LEN: usize = 20;
    const UDP_HEADER_LEN: usize = 8;
    const IPV4_PROTO_UDP: u8 = 17;
    const ETHERTYPE_IPV4: [u8; 2] = [0x08, 0x00];

    /// Parses an Ethernet or IPv4 frame containing an IPv4 UDP datagram.
    fn parse_udp_ipv4_frame(
        medium: Medium,
        frame: &[u8],
    ) -> Option<(Ipv4Address, Ipv4Address, u16, u16, &[u8])> {
        let ip = match medium {
            Medium::Ethernet => {
                if frame.len() < ETH_HEADER_LEN || frame[12..14] != ETHERTYPE_IPV4 {
                    return None;
                }
                &frame[ETH_HEADER_LEN..]
            }
            Medium::Ip => frame,
        };
        if ip.len() < IPV4_HEADER_LEN {
            return None;
        }
        if ip[0] >> 4 != 4 {
            return None;
        }
        let ihl = usize::from(ip[0] & 0x0f) * 4;
        if ihl < IPV4_HEADER_LEN || ip.len() < ihl {
            return None;
        }
        let total_len = usize::from(u16::from_be_bytes([ip[2], ip[3]]));
        if total_len < ihl + UDP_HEADER_LEN || total_len > ip.len() {
            return None;
        }
        // Reject fragmented datagrams.
        let frag = u16::from_be_bytes([ip[6], ip[7]]);
        if (frag & 0x3fff) != 0 {
            return None;
        }
        if ip[9] != IPV4_PROTO_UDP {
            return None;
        }
        let src_ip = Ipv4Address::new(ip[12], ip[13], ip[14], ip[15]);
        let dst_ip = Ipv4Address::new(ip[16], ip[17], ip[18], ip[19]);
        let udp = &ip[ihl..total_len];
        let src_port = u16::from_be_bytes([udp[0], udp[1]]);
        let dst_port = u16::from_be_bytes([udp[2], udp[3]]);
        let udp_len = usize::from(u16::from_be_bytes([udp[4], udp[5]]));
        if udp_len < UDP_HEADER_LEN || udp_len > udp.len() {
            return None;
        }
        // RFC 1122 section 3.2.1.2: "A host MUST verify the IP header checksum
        // on every received datagram and silently discard every datagram that
        // has a bad checksum"; section 4.1.3.4: "If a UDP datagram is received
        // with a checksum that is non-zero and invalid, UDP MUST silently
        // discard the datagram."
        if internet_checksum(&ip[..ihl]) != 0 {
            return None;
        }
        let udp = &udp[..udp_len];
        if (u16::from_be_bytes([udp[6], udp[7]]) != 0) & !udp_checksum_ok(src_ip, dst_ip, udp) {
            return None;
        }
        Some((
            src_ip,
            dst_ip,
            src_port,
            dst_port,
            &udp[UDP_HEADER_LEN..udp_len],
        ))
    }

    /// Builds an IPv4 UDP datagram (wrapped in Ethernet when `medium == Medium::Ethernet`).
    #[expect(
        clippy::too_many_arguments,
        reason = "internal frame builder combining link, IPv4, and UDP fields"
    )]
    fn build_udp_ipv4_frame(
        medium: Medium,
        src_mac: [u8; 6],
        dst_mac: [u8; 6],
        ip_id: u16,
        src_ip: Ipv4Address,
        dst_ip: Ipv4Address,
        src_port: u16,
        dst_port: u16,
        payload: &[u8],
        out: &mut [u8],
    ) -> usize {
        let eth_len = match medium {
            Medium::Ethernet => ETH_HEADER_LEN,
            Medium::Ip => 0,
        };
        let udp_len = UDP_HEADER_LEN + payload.len();
        let ip_len = IPV4_HEADER_LEN + udp_len;
        let total = eth_len + ip_len;
        if total > out.len() {
            return 0;
        }

        if medium == Medium::Ethernet {
            out[0..6].copy_from_slice(&dst_mac);
            out[6..12].copy_from_slice(&src_mac);
            out[12..14].copy_from_slice(&ETHERTYPE_IPV4);
        }

        let ip = &mut out[eth_len..eth_len + ip_len];
        ip[0] = 0x45; // IPv4, IHL = 5
        ip[1] = 0;
        ip[2..4].copy_from_slice(&(ip_len as u16).to_be_bytes());
        ip[4..6].copy_from_slice(&ip_id.to_be_bytes());
        ip[6..8].copy_from_slice(&[0, 0]);
        ip[8] = 64; // TTL
        ip[9] = IPV4_PROTO_UDP;
        ip[10..12].copy_from_slice(&[0, 0]);
        ip[12..16].copy_from_slice(&src_ip.octets());
        ip[16..20].copy_from_slice(&dst_ip.octets());
        let hdr_cksum = internet_checksum(&ip[..IPV4_HEADER_LEN]);
        ip[10..12].copy_from_slice(&hdr_cksum.to_be_bytes());

        let udp = &mut ip[IPV4_HEADER_LEN..];
        udp[0..2].copy_from_slice(&src_port.to_be_bytes());
        udp[2..4].copy_from_slice(&dst_port.to_be_bytes());
        udp[4..6].copy_from_slice(&(udp_len as u16).to_be_bytes());
        udp[6..8].copy_from_slice(&[0, 0]);
        udp[UDP_HEADER_LEN..].copy_from_slice(payload);

        let udp_cksum = udp_ipv4_checksum(src_ip, dst_ip, udp);
        udp[6..8].copy_from_slice(&udp_cksum.to_be_bytes());

        total
    }

    fn checksum_add(mut acc: u32, data: &[u8]) -> u32 {
        let mut i = 0;
        while i + 1 < data.len() {
            acc += u32::from(u16::from_be_bytes([data[i], data[i + 1]]));
            i += 2;
        }
        if i < data.len() {
            acc += u32::from(data[i]) << 8;
        }
        acc
    }

    const fn checksum_finish(mut acc: u32) -> u16 {
        while (acc >> 16) != 0 {
            acc = (acc & 0xffff) + (acc >> 16);
        }
        !(acc as u16)
    }

    fn internet_checksum(data: &[u8]) -> u16 {
        checksum_finish(checksum_add(0, data))
    }

    /// Whether the checksum of the UDP datagram `udp` (its field included) from
    /// `src_ip` to `dst_ip` is right: the sum over the pseudo-header and the
    /// datagram is all ones.
    fn udp_checksum_ok(src_ip: Ipv4Address, dst_ip: Ipv4Address, udp: &[u8]) -> bool {
        let mut pseudo = [0u8; 12];
        pseudo[0..4].copy_from_slice(&src_ip.octets());
        pseudo[4..8].copy_from_slice(&dst_ip.octets());
        pseudo[9] = IPV4_PROTO_UDP;
        pseudo[10..12].copy_from_slice(&(udp.len() as u16).to_be_bytes());
        checksum_finish(checksum_add(checksum_add(0, &pseudo), udp)) == 0
    }

    fn udp_ipv4_checksum(src_ip: Ipv4Address, dst_ip: Ipv4Address, udp: &[u8]) -> u16 {
        let mut pseudo = [0u8; 12];
        pseudo[0..4].copy_from_slice(&src_ip.octets());
        pseudo[4..8].copy_from_slice(&dst_ip.octets());
        pseudo[8] = 0;
        pseudo[9] = IPV4_PROTO_UDP;
        pseudo[10..12].copy_from_slice(&(udp.len() as u16).to_be_bytes());
        let mut acc = checksum_add(0, &pseudo);
        acc = checksum_add(acc, udp);
        let c = checksum_finish(acc);
        if c == 0 { 0xffff } else { c }
    }

    const MAC: EthernetAddress = EthernetAddress([0x02, 0x00, 0x00, 0x00, 0x00, 0x01]);
    const SERVER_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 1);
    const CLIENT_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 42);
    const ROUTER_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 254);
    const DNS1: Ipv4Address = Ipv4Address::new(1, 1, 1, 1);
    const DNS2: Ipv4Address = Ipv4Address::new(8, 8, 8, 8);

    /// A send of `kind` from `source`.
    fn send_of(kind: SendType, source: Ipv4Address) -> DhcpSend {
        DhcpSend {
            kind,
            xid: 7,
            secs: 0,
            broadcast: false,
            ciaddr: source.to_bits(),
            server_id: None,
            requested_ip: None,
            lease_time: None,
            prl: fictionet_engine_dhcp::Prl::Omitted,
            extras: false,
            diagnostic: fictionet_engine_dhcp::Diagnostic::None,
            source: source.to_bits(),
            destination: SERVER_IP.to_bits(),
            link_broadcast: false,
        }
    }

    /// The kinds queued, first to last.
    fn kinds(q: &mut PendingSends) -> Vec<SendType> {
        let mut out = Vec::new();
        while let Some(send) = q.pop() {
            out.push(send.kind);
        }
        out
    }

    /// RFC 2131 section 4.4.5: a renewal's DHCPREQUEST waiting for the
    /// server's hardware address goes when the rebinding DHCPREQUEST is
    /// queued at T2; a DHCPRELEASE queued between them stays, in order.
    /// When the client stops using its address, the exchange messages
    /// sent from it go; a DHCPDISCOVER from no address and the
    /// DHCPRELEASE stay. A first send that changes ends the wait for the
    /// link.
    #[test]
    fn a_new_exchange_message_retires_the_queued_ones() {
        let mut q = PendingSends::new();
        q.push(send_of(SendType::Request, CLIENT_IP));
        q.waiting = true;
        q.push(send_of(SendType::Release, CLIENT_IP));
        assert!(q.waiting, "the first send is the same");
        q.push(send_of(SendType::Request, CLIENT_IP));
        assert!(!q.waiting, "the first send changed");
        assert_eq!(kinds(&mut q), [SendType::Release, SendType::Request]);

        q.push(send_of(SendType::Request, CLIENT_IP));
        q.push(send_of(SendType::Release, CLIENT_IP));
        q.retire(|send| is_exchange(send) & (send.source == CLIENT_IP.to_bits()));
        q.push(send_of(SendType::Decline, Ipv4Address::UNSPECIFIED));
        assert_eq!(kinds(&mut q), [SendType::Release, SendType::Decline]);
    }

    /// Builds a valid RFC 2131 server reply (OFFER = 2, ACK = 5, NAK = 6).
    fn build_server_reply(msg_type: u8, xid: u32, yiaddr: Ipv4Address, lease_secs: u32) -> Vec<u8> {
        let mut buf = vec![0u8; 240];
        buf[0] = 2; // BOOTREPLY
        buf[1] = 1; // Ethernet
        buf[2] = 6; // hlen
        buf[4..8].copy_from_slice(&xid.to_be_bytes());
        buf[16..20].copy_from_slice(&yiaddr.octets());
        buf[28..34].copy_from_slice(&MAC.0);
        buf[236..240].copy_from_slice(&[99, 130, 83, 99]);

        let push = |out: &mut Vec<u8>, code: u8, val: &[u8]| {
            out.push(code);
            out.push(val.len() as u8);
            out.extend_from_slice(val);
        };

        push(&mut buf, 53, &[msg_type]);
        push(&mut buf, 54, &SERVER_IP.octets());
        let mut cid = vec![1];
        cid.extend_from_slice(&MAC.0);
        push(&mut buf, 61, &cid);
        if msg_type != 6 {
            push(&mut buf, 51, &lease_secs.to_be_bytes());
            push(&mut buf, 1, &[255, 255, 255, 0]);
            push(&mut buf, 3, &ROUTER_IP.octets());
            let mut dns = Vec::new();
            dns.extend_from_slice(&DNS1.octets());
            dns.extend_from_slice(&DNS2.octets());
            push(&mut buf, 6, &dns);
        }
        buf.push(255);
        if buf.len() < 300 {
            buf.resize(300, 0);
        }
        buf
    }

    fn extract_xid(dhcp_bytes: &[u8]) -> u32 {
        u32::from_be_bytes([dhcp_bytes[4], dhcp_bytes[5], dhcp_bytes[6], dhcp_bytes[7]])
    }

    fn extract_msg_type(dhcp_bytes: &[u8]) -> u8 {
        let m = dhcp::decode(dhcp_bytes).expect("valid outgoing DHCP message");
        match m.kind {
            dhcp::MessageType::Discover => 1,
            dhcp::MessageType::Offer => 2,
            dhcp::MessageType::Request => 3,
            dhcp::MessageType::Decline => 4,
            dhcp::MessageType::Ack => 5,
            dhcp::MessageType::Nak => 6,
            dhcp::MessageType::Release => 7,
            dhcp::MessageType::Inform => 8,
        }
    }

    /// Safe counting `Waker` built via `alloc::task::Wake` (zero `unsafe`).
    #[cfg(feature = "async")]
    struct CountWake(AtomicUsize);

    #[cfg(feature = "async")]
    impl alloc::task::Wake for CountWake {
        fn wake(self: Arc<Self>) {
            self.0.fetch_add(1, Ordering::SeqCst);
        }

        fn wake_by_ref(self: &Arc<Self>) {
            self.0.fetch_add(1, Ordering::SeqCst);
        }
    }

    #[cfg(feature = "async")]
    fn count_waker() -> (Arc<CountWake>, Waker) {
        let counter = Arc::new(CountWake(AtomicUsize::new(0)));
        let waker = Waker::from(Arc::clone(&counter));
        (counter, waker)
    }

    /// In-memory Ethernet `Device` for full `Interface::poll` integration tests.
    struct LoopbackDevice {
        rx_queue: Vec<Vec<u8>>,
        tx_queue: Vec<Vec<u8>>,
        medium: Medium,
    }

    impl LoopbackDevice {
        fn new(medium: Medium) -> Self {
            Self {
                rx_queue: Vec::new(),
                tx_queue: Vec::new(),
                medium,
            }
        }

        fn push_rx(&mut self, frame: Vec<u8>) {
            self.rx_queue.push(frame);
        }

        fn pop_tx(&mut self) -> Option<Vec<u8>> {
            if self.tx_queue.is_empty() {
                None
            } else {
                Some(self.tx_queue.remove(0))
            }
        }
    }

    struct VecRx(Vec<u8>);
    impl RxToken for VecRx {
        fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
            f(&self.0)
        }
    }

    struct VecTx<'a>(&'a mut Vec<Vec<u8>>);
    impl TxToken for VecTx<'_> {
        fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
            let mut buf = vec![0u8; len];
            let res = f(&mut buf);
            self.0.push(buf);
            res
        }
    }

    impl Device for LoopbackDevice {
        type RxToken<'a>
            = VecRx
        where
            Self: 'a;
        type TxToken<'a>
            = VecTx<'a>
        where
            Self: 'a;

        fn receive(
            &mut self,
            _timestamp: Instant,
        ) -> Option<(Self::RxToken<'_>, Self::TxToken<'_>)> {
            if self.rx_queue.is_empty() {
                None
            } else {
                let frame = self.rx_queue.remove(0);
                Some((VecRx(frame), VecTx(&mut self.tx_queue)))
            }
        }

        fn transmit(&mut self, _timestamp: Instant) -> Option<Self::TxToken<'_>> {
            Some(VecTx(&mut self.tx_queue))
        }

        fn capabilities(&self) -> DeviceCapabilities {
            DeviceCapabilities {
                medium: self.medium,
                max_transmission_unit: 1514,
                ..DeviceCapabilities::default()
            }
        }
    }

    fn drive_to_bound(
        sock: &mut Socket<'_>,
        hw: HardwareAddress,
        seed: &mut Stream,
        t0: Instant,
    ) -> Instant {
        assert!(!sock.dispatch(t0, hw, seed, |_, _, _, _, _| panic!("too early")));
        let t_discover = sock.poll_at().expect("startup wake scheduled");
        assert!(t_discover >= t0 + Duration::from_secs(1));
        assert!(t_discover <= t0 + Duration::from_secs(10));

        let mut xid = 0;
        assert!(
            sock.dispatch(t_discover, hw, seed, |src, dst, sp, dp, payload| {
                assert_eq!(src, Ipv4Address::UNSPECIFIED);
                assert_eq!(dst, Ipv4Address::BROADCAST);
                assert_eq!(sp, DHCP_CLIENT_PORT);
                assert_eq!(dp, DHCP_SERVER_PORT);
                assert_eq!(extract_msg_type(payload), 1);
                xid = extract_xid(payload);
            })
        );
        assert_eq!(sock.phase(), Some(Phase::Selecting));

        let server_ep = IpEndpoint::new(IpAddress::Ipv4(SERVER_IP), DHCP_SERVER_PORT);
        let client_ep = IpEndpoint::new(IpAddress::Ipv4(Ipv4Address::BROADCAST), DHCP_CLIENT_PORT);
        let offer = build_server_reply(2, xid, CLIENT_IP, 600);
        assert!(sock.process(t_discover, hw, seed, server_ep, client_ep, &offer));
        assert_eq!(sock.phase(), Some(Phase::Requesting));
        assert!(
            sock.dispatch(t_discover, hw, seed, |src, dst, _, _, payload| {
                assert_eq!(src, Ipv4Address::UNSPECIFIED);
                assert_eq!(dst, Ipv4Address::BROADCAST);
                assert_eq!(extract_msg_type(payload), 3);
                assert_eq!(extract_xid(payload), xid);
            })
        );

        let ack = build_server_reply(5, xid, CLIENT_IP, 600);
        assert!(sock.process(t_discover, hw, seed, server_ep, client_ep, &ack));
        assert_eq!(sock.phase(), Some(Phase::Bound));
        t_discover
    }

    #[test]
    fn dora_bind_renew_rebind_expire_and_waker() {
        let mut rx_buf = [0u8; 576];
        let mut sock = Socket::new();
        sock.set_receive_packet_buffer(&mut rx_buf);
        assert_eq!(sock.poll(), Some(Event::Deconfigured));
        assert_eq!(sock.poll(), None);

        #[cfg(feature = "async")]
        let (wake_count, waker) = count_waker();
        #[cfg(feature = "async")]
        sock.register_waker(&waker);
        let hw = HardwareAddress::Ethernet(MAC);
        let seed = &mut Stream::new(key(0x1234_5678_9abc_def0));

        let t_discover = drive_to_bound(&mut sock, hw, seed, Instant::from_secs(100));
        #[cfg(feature = "async")]
        assert_eq!(wake_count.0.load(Ordering::SeqCst), 1);
        match sock.poll() {
            Some(Event::Configured(cfg)) => {
                assert_eq!(cfg.address, Ipv4Cidr::new(CLIENT_IP, 24));
                assert_eq!(cfg.router, Some(ROUTER_IP));
                assert_eq!(cfg.dns_servers.as_slice(), &[DNS1, DNS2]);
                assert_eq!(cfg.server.identifier, SERVER_IP);
                assert_eq!(cfg.server.address, SERVER_IP);
                assert!(cfg.packet.is_some());
            }
            other => panic!("expected Configured, got {other:?}"),
        }
        assert_eq!(sock.poll(), None);

        // Advance to T1 -> Renewing (unicast DHCPREQUEST to SERVER_IP).
        let t1 = sock.poll_at().expect("T1 timer scheduled");
        assert!(sock.dispatch(t1, hw, seed, |src, dst, _, _, payload| {
            assert_eq!(src, CLIENT_IP);
            assert_eq!(dst, SERVER_IP);
            assert_eq!(extract_msg_type(payload), 3);
        }));
        assert_eq!(sock.phase(), Some(Phase::Renewing));

        // Advance past T2 -> Rebinding (broadcast DHCPREQUEST).
        let t_rebind = t_discover + Duration::from_secs(560);
        let mut saw_rebind = false;
        while sock.dispatch(t_rebind, hw, seed, |src, dst, _, _, payload| {
            if dst == Ipv4Address::BROADCAST && extract_msg_type(payload) == 3 {
                assert_eq!(src, CLIENT_IP);
                saw_rebind = true;
            }
        }) {}
        assert!(saw_rebind);
        assert_eq!(sock.phase(), Some(Phase::Rebinding));

        // Re-register waker and advance past lease expiry -> Deconfigured + Waker woken!
        #[cfg(feature = "async")]
        sock.register_waker(&waker);
        let t_exp = t_discover + Duration::from_secs(601);
        let _ = sock.dispatch(t_exp, hw, seed, |_, _, _, _, _| {});
        assert_eq!(sock.phase(), Some(Phase::Init));
        #[cfg(feature = "async")]
        assert_eq!(wake_count.0.load(Ordering::SeqCst), 2);
        assert_eq!(sock.poll(), Some(Event::Deconfigured));
    }

    #[test]
    fn nak_deconfigures_and_restarts_discovery() {
        let mut sock = Socket::new();
        let _ = sock.poll();
        let hw = HardwareAddress::Ethernet(MAC);
        let seed = &mut Stream::new(key(42));
        let t0 = Instant::ZERO;
        let _ = sock.dispatch(t0, hw, seed, |_, _, _, _, _| {});
        let t1 = sock.poll_at().unwrap();

        let mut xid = 0;
        assert!(sock.dispatch(t1, hw, seed, |_, _, _, _, p| xid = extract_xid(p)));
        let server_ep = IpEndpoint::new(IpAddress::Ipv4(SERVER_IP), DHCP_SERVER_PORT);
        let client_ep = IpEndpoint::new(IpAddress::Ipv4(Ipv4Address::BROADCAST), DHCP_CLIENT_PORT);

        let offer = build_server_reply(2, xid, CLIENT_IP, 600);
        assert!(sock.process(t1, hw, seed, server_ep, client_ep, &offer));
        assert!(sock.dispatch(t1, hw, seed, |_, _, _, _, _| {}));

        // NAK during Requesting restarts to Init.
        let nak = build_server_reply(6, xid, Ipv4Address::UNSPECIFIED, 0);
        assert!(sock.process(t1, hw, seed, server_ep, client_ep, &nak));
        assert_eq!(sock.phase(), Some(Phase::Init));
    }

    #[test]
    fn interface_poll_end_to_end_ethernet_dora() {
        let mut device = LoopbackDevice::new(Medium::Ethernet);
        let mut iface = Interface::new(
            IfaceConfig::for_test(HardwareAddress::Ethernet(MAC), 0),
            &mut device,
            Instant::ZERO,
        );
        let mut storage = [SocketStorage::EMPTY; 2];
        let mut sockets = SocketSet::new(&mut storage[..]);
        let dhcp_handle = sockets.add(Socket::new());

        // Drain initial Deconfigured.
        assert_eq!(
            sockets.get_mut::<Socket<'_>>(dhcp_handle).poll(),
            Some(Event::Deconfigured)
        );

        // First poll boots DHCP client; poll_at gives startup delay.
        iface.poll(Instant::ZERO, &mut device, &mut sockets);
        let t_disc = iface
            .poll_at(Instant::ZERO, &sockets)
            .expect("DHCP startup timer");
        iface.poll(t_disc, &mut device, &mut sockets);

        // Device transmitted an Ethernet+IPv4+UDP DHCPDISCOVER frame.
        let disc_frame = device.pop_tx().expect("DHCPDISCOVER frame");
        let (_, _, sp, dp, disc_payload) =
            parse_udp_ipv4_frame(Medium::Ethernet, &disc_frame).expect("valid UDP/IPv4 frame");
        assert_eq!(sp, DHCP_CLIENT_PORT);
        assert_eq!(dp, DHCP_SERVER_PORT);
        assert_eq!(extract_msg_type(disc_payload), 1);
        let xid = extract_xid(disc_payload);

        // Inject DHCPOFFER Ethernet frame into device.
        let offer = build_server_reply(2, xid, CLIENT_IP, 300);
        let mut offer_frame = [0u8; 640];
        let n = build_udp_ipv4_frame(
            Medium::Ethernet,
            [0x02, 0xaa, 0xbb, 0xcc, 0xdd, 0xee],
            EthernetAddress::BROADCAST.0,
            1,
            SERVER_IP,
            Ipv4Address::BROADCAST,
            DHCP_SERVER_PORT,
            DHCP_CLIENT_PORT,
            &offer,
            &mut offer_frame,
        );
        device.push_rx(offer_frame[..n].to_vec());
        iface.poll(t_disc, &mut device, &mut sockets);

        // Device transmitted DHCPREQUEST frame.
        let req_frame = device.pop_tx().expect("DHCPREQUEST frame");
        let (_, _, _, _, req_payload) =
            parse_udp_ipv4_frame(Medium::Ethernet, &req_frame).expect("valid UDP/IPv4 frame");
        assert_eq!(extract_msg_type(req_payload), 3);
        assert_eq!(extract_xid(req_payload), xid);

        // Inject DHCPACK Ethernet frame -> Event::Configured!
        let ack = build_server_reply(5, xid, CLIENT_IP, 300);
        let mut ack_frame = [0u8; 640];
        let n = build_udp_ipv4_frame(
            Medium::Ethernet,
            [0x02, 0xaa, 0xbb, 0xcc, 0xdd, 0xee],
            EthernetAddress::BROADCAST.0,
            2,
            SERVER_IP,
            Ipv4Address::BROADCAST,
            DHCP_SERVER_PORT,
            DHCP_CLIENT_PORT,
            &ack,
            &mut ack_frame,
        );
        device.push_rx(ack_frame[..n].to_vec());
        iface.poll(t_disc, &mut device, &mut sockets);

        match sockets.get_mut::<Socket<'_>>(dhcp_handle).poll() {
            Some(Event::Configured(cfg)) => {
                assert_eq!(cfg.address, Ipv4Cidr::new(CLIENT_IP, 24));
                assert_eq!(cfg.router, Some(ROUTER_IP));
                assert_eq!(cfg.dns_servers.as_slice(), &[DNS1, DNS2]);
            }
            other => panic!("expected Configured via Interface::poll, got {other:?}"),
        }
    }

    #[test]
    fn manual_probe_conflict_declines_and_waits_ten_seconds() {
        let mut sock = Socket::new();
        sock.set_auto_probe(false);
        let _ = sock.poll();

        let hw = HardwareAddress::Ethernet(MAC);
        let seed = &mut Stream::new(key(77));
        let _ = sock.dispatch(Instant::ZERO, hw, seed, |_, _, _, _, _| {});
        let t1 = sock.poll_at().unwrap();
        let mut xid = 0;
        assert!(sock.dispatch(t1, hw, seed, |_, _, _, _, p| xid = extract_xid(p)));

        let server_ep = IpEndpoint::new(IpAddress::Ipv4(SERVER_IP), DHCP_SERVER_PORT);
        let client_ep = IpEndpoint::new(IpAddress::Ipv4(Ipv4Address::BROADCAST), DHCP_CLIENT_PORT);
        let offer = build_server_reply(2, xid, CLIENT_IP, 600);
        assert!(sock.process(t1, hw, seed, server_ep, client_ep, &offer));
        assert!(sock.dispatch(t1, hw, seed, |_, _, _, _, _| {}));

        let ack = build_server_reply(5, xid, CLIENT_IP, 600);
        assert!(sock.process(t1, hw, seed, server_ep, client_ep, &ack));
        assert_eq!(sock.pending_probe(), Some(CLIENT_IP));
        assert_eq!(sock.poll(), None);

        // Report conflict -> DHCPDECLINE emitted, restart delayed >= 10 s (RFC 2131 §3.1 step 5).
        sock.report_probe(CLIENT_IP, true);
        assert_eq!(sock.pending_probe(), None);
        assert_eq!(sock.phase(), Some(Phase::Init));

        let mut saw_decline = false;
        assert!(sock.dispatch(t1, hw, seed, |src, dst, _, _, p| {
            assert_eq!(src, Ipv4Address::UNSPECIFIED);
            assert_eq!(dst, Ipv4Address::BROADCAST);
            assert_eq!(extract_msg_type(p), 4); // DHCPDECLINE
            saw_decline = true;
        }));
        assert!(saw_decline);
        let next_wake = sock.poll_at().expect("restart timer");
        assert!(next_wake >= t1 + Duration::from_secs(10));
    }

    #[test]
    fn reset_and_release_deconfigure_and_wake() {
        let mut sock = Socket::new();
        let opts = [DhcpOption {
            kind: 12,
            data: b"fictionet-host",
        }];
        sock.set_outgoing_options(&opts);
        let _ = sock.poll();

        let hw = HardwareAddress::Ethernet(MAC);
        let seed = &mut Stream::new(key(99));
        let _ = sock.dispatch(Instant::ZERO, hw, seed, |_, _, _, _, _| {});
        let t1 = sock.poll_at().unwrap();
        let mut xid = 0;
        assert!(sock.dispatch(t1, hw, seed, |_, _, _, _, p| {
            xid = extract_xid(p);
            let m = dhcp::decode(p).expect("valid DISCOVER");
            let mut buf = [0u8; 32];
            assert_eq!(
                dhcp::option(p, m.overload, 12, &mut buf),
                dhcp::Value::Held(b"fictionet-host".len())
            );
            assert_eq!(&buf[..b"fictionet-host".len()], b"fictionet-host");
        }));

        let server_ep = IpEndpoint::new(IpAddress::Ipv4(SERVER_IP), DHCP_SERVER_PORT);
        let client_ep = IpEndpoint::new(IpAddress::Ipv4(Ipv4Address::BROADCAST), DHCP_CLIENT_PORT);
        assert!(sock.process(
            t1,
            hw,
            seed,
            server_ep,
            client_ep,
            &build_server_reply(2, xid, CLIENT_IP, 600)
        ));
        assert!(sock.dispatch(t1, hw, seed, |_, _, _, _, _| {}));
        assert!(sock.process(
            t1,
            hw,
            seed,
            server_ep,
            client_ep,
            &build_server_reply(5, xid, CLIENT_IP, 600)
        ));
        assert!(matches!(sock.poll(), Some(Event::Configured(_))));

        // Release sends unicast DHCPRELEASE, wakes waker, and emits Deconfigured.
        #[cfg(feature = "async")]
        let (wake_count, waker) = count_waker();
        #[cfg(feature = "async")]
        sock.register_waker(&waker);
        sock.release();
        #[cfg(feature = "async")]
        assert_eq!(wake_count.0.load(Ordering::SeqCst), 1);
        assert_eq!(sock.poll(), Some(Event::Deconfigured));

        let mut saw_release = false;
        assert!(sock.dispatch(t1, hw, seed, |src, dst, _, _, p| {
            assert_eq!(src, CLIENT_IP);
            assert_eq!(dst, SERVER_IP);
            assert_eq!(extract_msg_type(p), 7); // DHCPRELEASE
            saw_release = true;
        }));
        assert!(saw_release);

        // Reset clears state back to unbooted.
        sock.reset();
        assert_eq!(sock.phase(), None);
    }

    #[test]
    fn dispatch_sends_nothing_when_encoding_fails() {
        let mut sock = Socket::new();
        let _ = sock.poll();
        let hw = HardwareAddress::Ethernet(MAC);
        let seed = &mut Stream::new(key(101));

        // Boot the client and advance to the first queued DISCOVER.
        let _ = sock.dispatch(Instant::ZERO, hw, seed, |_, _, _, _, _| {});
        let t1 = sock.poll_at().expect("initial discover wake");

        // A buffer shorter than the 300-octet minimum forces encoding to fail.
        let mut short = [0u8; 64];
        let mut emitted = None;
        let sent = sock.dispatch_into(t1, hw, seed, &mut short, |_, _, _, _, payload| {
            emitted = Some(payload.len());
        });
        assert!(!sent, "failed encode must report false");
        assert_eq!(emitted, None, "failed encode must not emit a datagram");
    }

    #[test]
    fn next_outgoing_drops_unencodable_send_without_marking_in_socket() {
        let mut sock = Socket::new();
        let _ = sock.poll();
        let hw = HardwareAddress::Ethernet(MAC);
        let seed = &mut Stream::new(key(102));

        let _ = sock.dispatch(Instant::ZERO, hw, seed, |_, _, _, _, _| {});
        let t1 = sock.poll_at().expect("initial discover wake");

        let mut short = [0u8; 64];
        let out = sock.next_outgoing_into(t1, hw, seed, &mut short);
        assert!(out.is_none(), "failed encode must return None");
        let client = sock.client().expect("booted client");
        assert!(
            client.pending_sends.is_empty(),
            "failed send must be removed from the pending queue"
        );
        assert_eq!(
            client.in_socket, None,
            "failed send must not mark a message as held in the UDP socket"
        );
    }
}
