#![no_std]
// The shapes Aeneas translates to definitions (crm aeneas-rust-guide): an
// explicit `match` per `Option` instead of `?`, `map` or `unwrap_or`; a
// `match` instead of `==` on enums; plain arithmetic with an explicit
// bound check instead of `saturating_sub`, `abs_diff` or `is_multiple_of`;
// one early-return check per condition; and `mem::replace` with an empty
// value instead of `mem::take`, which Aeneas leaves opaque.
#![allow(
    clippy::question_mark,
    clippy::collapsible_if,
    clippy::collapsible_else_if,
    clippy::collapsible_match,
    clippy::manual_map,
    clippy::single_match,
    clippy::len_zero,
    clippy::manual_unwrap_or_default,
    clippy::manual_is_multiple_of,
    clippy::implicit_saturating_sub,
    clippy::manual_abs_diff,
    clippy::manual_div_ceil,
    clippy::manual_unwrap_or,
    clippy::redundant_pattern_matching,
    clippy::mem_replace_with_default
)]
//! The DHCP client of one interface (RFC 2131 sections 3 and 4, RFC 2132,
//! RFC 6842 section 3), written from `ClientOperation`, `ClientPump` and
//! `ClientTransition` in `crates/engines/dhcp/verification/DhcpEngineSpec.lean`.
//! No I/O: the caller hands in elapsed time, received messages, address
//! probe results and commands, and drains outputs one at a time.
//!
//! State is fixed by the types: at most `OFFERS` collected offers and at
//! most `OUT` queued outputs. A received message stays in the caller's
//! buffer `B` (an owned range, such as a reference-counted slice): an
//! offer, a lease and a configuration notice keep that buffer and its
//! codec reading, and read option values from it when they are needed.
//!
//! Memory comes from the caller. The configuration ([`ClientConfig`]) is
//! read in place for the client's whole life. [`layout`] computes the
//! arena a configuration needs, where option values split over several
//! instances are joined; the caller makes it once and hands it to
//! [`Client::new`] as [`Arenas`]. The client allocates nothing.
//!
//! Each public call first runs the timers that are due (expiry first),
//! then handles its input, then runs the timers its input made due, as
//! `ClientTransition` does. Ordinary work stops when the output queue has
//! no room for one more action and its three reserved deadline outputs;
//! lease expiry, T1 and T2 never wait for room.
//!
//! The DHCP server is in [`server`].

#[cfg(test)]
extern crate std;

// The tests share the test suites' configuration builder, which names the
// crate.
#[cfg(test)]
extern crate self as fictionet_engine_dhcp;

mod values;

pub mod server;

#[cfg(test)]
mod tests;

use fictionet_core::{Queue, Time};
use fictionet_proto_dhcp::dhcp;

use server::Span;
pub use values::{configuration_code, valid};

/// The limited broadcast address 255.255.255.255.
pub const BROADCAST: u32 = 0xffff_ffff;

/// The broadcast address of `address`'s subnet under `mask` (RFC 1122
/// section 3.3.6). A subnet of one or two addresses has none of its own:
/// "The limited broadcast MUST be used" (RFC 3021 section 2.2).
const fn broadcast_address(address: u32, mask: u32) -> u32 {
    if mask | 1 == BROADCAST {
        BROADCAST
    } else {
        address | !mask
    }
}

/// The largest clock reading, entropy index and try count the client
/// takes. Every deadline is a reading plus at most `2^42` milliseconds, so
/// no sum overflows. A call that would pass it is refused.
pub const LIMIT: u64 = 1 << 62;

/// A lease or timer duration (RFC 2131 section 3.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Duration {
    Seconds(u32),
    /// 0xffffffff on the wire.
    Infinity,
}

/// `durLe`: the order of durations, infinity last.
fn dur_le(a: Duration, b: Duration) -> bool {
    match b {
        Duration::Infinity => true,
        Duration::Seconds(y) => match a {
            Duration::Seconds(x) => x <= y,
            Duration::Infinity => false,
        },
    }
}

/// RFC 2131 section 3.3: a duration option value.
fn duration_of(word: u32) -> Duration {
    if word == 0xffff_ffff {
        Duration::Infinity
    } else {
        Duration::Seconds(word)
    }
}

/// RFC 2131 section 4.4.5: a timer in milliseconds after the lease's
/// origin, `None` for never (`relativeTimer`).
fn relative_timer(
    lease: Duration,
    explicit: Option<Duration>,
    numerator: u64,
    denominator: u64,
) -> Option<u64> {
    match explicit {
        Some(Duration::Seconds(n)) => Some(1000 * n as u64),
        Some(Duration::Infinity) => None,
        None => match lease {
            Duration::Seconds(n) => Some(1000 * n as u64 * numerator / denominator),
            Duration::Infinity => None,
        },
    }
}

/// `timesOk`: T1 before T2 before the end, or all three never (an
/// infinite lease with no timers).
fn times_ok(t1: Option<u64>, t2: Option<u64>, end: Option<u64>) -> bool {
    let ordered = lt_t(t1, t2) & lt_t(t2, end);
    let never = matches!(t1, None) & matches!(t2, None) & matches!(end, None);
    ordered | never
}

/// `leaseTimers`: the lease's T1 and T2 relative to its start, from the
/// server's (`given1`, `given2`, each the default when the server gave
/// none), the defaults (`default1`, `default2`) and the lease's end (RFC
/// 2131 section 4.4.5: "T1 MUST be earlier than T2, which, in turn, MUST be
/// earlier than the time at which the client's lease will expire", "T1
/// defaults to (0.5 * duration_of_lease). T2 defaults to (0.875 *
/// duration_of_lease)"). The server's when they are in order; else T2 is
/// the server's when it is before the end, T1 the server's when it is
/// before that T2, each otherwise its default; when even so they are out
/// of order, both defaults; when those are too (a lease of zero seconds),
/// the end itself, so the lease has expired at once.
fn lease_timers(
    given1: Option<u64>,
    given2: Option<u64>,
    default1: Option<u64>,
    default2: Option<u64>,
    end: Option<u64>,
) -> (Option<u64>, Option<u64>) {
    if times_ok(given1, given2, end) {
        return (given1, given2);
    }
    let t2 = if lt_t(given2, end) { given2 } else { default2 };
    let t1 = if lt_t(given1, t2) { given1 } else { default1 };
    if times_ok(t1, t2, end) {
        return (t1, t2);
    }
    if times_ok(default1, default2, end) {
        return (default1, default2);
    }
    (end, end)
}

/// `ltT`: strict order of moments, `None` being never.
fn lt_t(a: Option<u64>, b: Option<u64>) -> bool {
    match a {
        None => false,
        Some(x) => match b {
            None => true,
            Some(y) => x < y,
        },
    }
}

/// `reached`: the moment has come.
fn reached(now: u64, target: Option<u64>) -> bool {
    match target {
        None => false,
        Some(t) => t <= now,
    }
}

/// `deadline`: milliseconds after `origin`, `None` for an infinite lease.
fn deadline(origin: u64, d: Duration) -> Option<u64> {
    match d {
        Duration::Seconds(n) => Some(origin + 1000 * n as u64),
        Duration::Infinity => None,
    }
}

/// Plus `offset`, `None` staying never.
fn after(origin: u64, offset: Option<u64>) -> Option<u64> {
    match offset {
        None => None,
        Some(t) => Some(origin + t),
    }
}

/// A set of option codes, one bit each.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Codes(pub [u64; 4]);

impl Codes {
    pub const NONE: Self = Codes([0; 4]);

    /// Whether `code` is in the set.
    pub fn has(&self, code: u8) -> bool {
        (self.0[(code / 64) as usize] >> (code % 64) as u32) & 1 == 1
    }

    fn add(&mut self, code: u8) {
        let word = (code / 64) as usize;
        self.0[word] |= 1u64 << (code % 64) as u32;
    }
}

/// The addresses the host may use now ([`Client::addresses`]), in the
/// order of `ClientState.addresses`.
#[derive(Clone, Copy, Debug)]
pub struct Addresses {
    /// The bound lease's address.
    pub bound: Option<u32>,
    /// A released address whose DHCPRELEASE is still queued.
    pub releasing: Option<u32>,
}

/// A received DHCP message: the caller's buffer and the codec's reading
/// of it. Made only by [`Received::new`], so the reading is
/// `dhcp::decode` of the payload and its 'op' agrees with its type.
#[derive(Clone, Debug)]
pub struct Received<B> {
    payload: B,
    reading: dhcp::Message,
}

impl<B: AsRef<[u8]>> Received<B> {
    /// The payload as a message the engine may take (`Deliverable`): it
    /// decodes, and its 'op' is BOOTREQUEST exactly when its type is one a
    /// client sends (RFC 2131 section 3.1, `Dhcp.Deviation.opMismatch`).
    /// `None` otherwise.
    pub fn new(payload: B) -> Option<Self> {
        let reading = match dhcp::decode(payload.as_ref()) {
            Ok(m) => m,
            Err(_) => return None,
        };
        if reading.direction_ok() {
            Some(Received { payload, reading })
        } else {
            None
        }
    }
}

impl<B> Received<B> {
    /// The caller's buffer.
    pub fn payload(&self) -> &B {
        &self.payload
    }

    /// The codec's reading of the payload.
    pub fn reading(&self) -> &dhcp::Message {
        &self.reading
    }
}

/// RFC 2132 sections 3 to 9: a configured parameter value. A list or a
/// string is a span of the values arena ([`Memory::Values`]) holding it in
/// the option's form: addresses and numbers as big-endian octets, four per
/// address, eight per pair, two per 16-bit number.
#[derive(Clone, Copy, Debug)]
pub enum Value {
    Addr(u32),
    Addrs(Span),
    AddrPairs(Span),
    I32(i32),
    U32(u32),
    U16(u16),
    U8(u8),
    Flag(bool),
    Text(Span),
    Opaque(Span),
    U16s(Span),
    /// RFC 2132 section 8.7: B, P, M and H node, as 1, 2, 4 and 8.
    NodeType(u8),
}

/// A configured parameter: an option code and its value.
#[derive(Clone, Copy, Debug)]
pub struct Parameter {
    pub code: u8,
    pub value: Value,
}

/// RFC 2131 sections 3.5 and 4.4.1: configuration from a server message.
/// Its parameters are the source message's configuration parameters
/// (options with a configuration code and a valid value), leaving out
/// vendor-specific information (option 43) unless `vendor`; then the
/// client's fallback parameters whose codes are not in `covered`; then a
/// subnet broadcast address (option 28) when one is derived (`configured`,
/// `broadcastDefault`).
#[derive(Debug)]
pub struct Configuration<B> {
    pub address: u32,
    /// The message the parameters, 'siaddr', 'sname' and 'file' come from.
    pub source: Option<Received<B>>,
    /// The vendor class in effect is one the client recognizes, so the
    /// source's vendor-specific information applies (RFC 2132 section 8.4).
    pub vendor: bool,
    pub covered: Codes,
    pub broadcast: Option<u32>,
}

impl<B: Clone> Clone for Configuration<B> {
    fn clone(&self) -> Self {
        Configuration {
            address: self.address,
            source: match &self.source {
                Some(m) => Some(m.clone()),
                None => None,
            },
            vendor: self.vendor,
            covered: self.covered,
            broadcast: self.broadcast,
        }
    }
}

/// RFC 2131 sections 3.3 and 4.4.5: a lease, with absolute deadlines in
/// milliseconds on the client's clock.
#[derive(Debug)]
pub struct Lease<B> {
    pub configuration: Configuration<B>,
    pub server: u32,
    pub origin: u64,
    pub t1: Option<u64>,
    pub t2: Option<u64>,
    pub expires: Option<u64>,
}

impl<B: Clone> Clone for Lease<B> {
    fn clone(&self) -> Self {
        Lease {
            configuration: self.configuration.clone(),
            server: self.server,
            origin: self.origin,
            t1: self.t1,
            t2: self.t2,
            expires: self.expires,
        }
    }
}

/// A collected offer: the message and its server identifier. The client's
/// preferences accept it (`acceptableOffer`).
#[derive(Clone, Debug)]
pub struct Offer<B> {
    pub message: Received<B>,
    pub server: u32,
}

/// RFC 2131 Figure 5 and section 4.4.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    Init,
    InitReboot,
    Selecting,
    Requesting,
    Bound,
    Renewing,
    Rebinding,
    Rebooting,
    Informing,
    Informed,
    Stopped,
}

/// RFC 2131 section 4.1: how transaction identifiers are chosen.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum XidPolicy {
    Random,
    Sequential,
    Reuse,
}

/// The message type of a client send (RFC 2131 Table 5).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SendType {
    Discover,
    Request,
    Decline,
    Release,
    Inform,
}

/// Which parameter request list a send carries (option 55).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Prl {
    /// None (DECLINE and RELEASE, RFC 2131 Table 5).
    Omitted,
    /// The configured list.
    Configured,
    /// The configured list without 51, 58 and 59 (INFORM before any
    /// DISCOVER, RFC 2131 section 4.4.3).
    Filtered,
}

/// The 'message' option (56) of a send.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Diagnostic {
    None,
    /// "Address in use" on DHCPDECLINE.
    InUse,
    /// "Released" on DHCPRELEASE.
    Released,
}

/// A message to send and where (RFC 2131 sections 4.1 and 4.4, Tables 4
/// and 5). The fields constant for the interface (hardware type and
/// address, client identifier, maximum message size, vendor class) are
/// the configuration's; `extras` says whether maximum size and vendor class
/// are included. Every send goes from port 68 to port 67.
#[derive(Clone, Copy, Debug)]
pub struct Send {
    pub kind: SendType,
    pub xid: u32,
    pub secs: u16,
    pub broadcast: bool,
    pub ciaddr: u32,
    pub server_id: Option<u32>,
    pub requested_ip: Option<u32>,
    pub lease_time: Option<Duration>,
    pub prl: Prl,
    pub extras: bool,
    pub diagnostic: Diagnostic,
    pub source: u32,
    pub destination: u32,
    pub link_broadcast: bool,
}

/// RFC 2131 sections 3.1, 3.2, 4.4.3, 4.4.5 and 4.4.6.
#[derive(Clone, Debug)]
pub enum Notice<B> {
    Initialized(Configuration<B>),
    StopAddress(u32),
    FailedAndRestarting,
    DefaultsForInform(Configuration<B>),
    AddressChanged(u32, u32),
    VendorUnavailable,
}

/// One output. Address checks use sender address 0 and the interface's
/// hardware address (RFC 2131 sections 3.1 and 4.4.1).
#[derive(Clone, Debug)]
pub enum Output<B> {
    Send(Send),
    CheckAddress(u32),
    AnnounceAddress(u32),
    Notice(Notice<B>),
}

/// RFC 2131 sections 3.1 and 4.4.1: an address probe's outcome.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProbeResult {
    Clear,
    InUse,
}

/// RFC 2131 sections 3.1, 3.2, 3.7, 4.4.3, 4.4.6: upper-layer commands.
#[derive(Debug)]
pub enum Command<B> {
    Boot(Option<Lease<B>>),
    NetworkChanged,
    Inform(u32),
    RenewEarly,
    Release,
}

/// What a command or probe call did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
    Consumed,
    /// No room for the call's output: try again after a drain.
    Busy,
    /// Not allowed in this state, or past [`LIMIT`]. Nothing changed.
    Refused,
}

/// One input to the client (`ClientAction`).
#[derive(Debug)]
pub enum Action<B> {
    /// Milliseconds that have passed.
    Tick(u64),
    /// A server message.
    Receive(Received<B>),
    /// The outcome of the check of an address.
    Probe(u32, ProbeResult),
    Command(Command<B>),
    /// Take the oldest output.
    Drain,
}

/// What [`Client::step`] did (`ClientObservation`).
#[derive(Debug)]
pub enum Observation<B> {
    Consumed,
    /// No room: a received message comes back to the caller, a probe
    /// result waits. Try again after a drain.
    Blocked(Option<Received<B>>),
    /// No room for a command's output.
    Busy,
    /// Not allowed in this state, or past [`LIMIT`]. Nothing changed.
    Refused,
    /// The oldest output, if any.
    Output(Option<Output<B>>),
}

/// Entropy by index (`Entropy` in the spec): independent uniform words,
/// and exact uniform draws from `0..=upper`. Both kinds share one index,
/// which the client advances for every draw.
pub trait Entropy {
    fn word(&self, index: u64) -> u32;
    fn bounded(&self, index: u64, upper: u64) -> u64;
}

/// The host's and interface's actual capabilities
/// (`DhcpHostDefaults.Context`). They decide which RFC 1122 and RFC 1256
/// defaults the client falls back on (RFC 2131 Appendix A).
#[derive(Clone, Copy, Debug)]
pub struct HostContext {
    /// The interface uses Ethernet encapsulation (option 36).
    pub ethernet: bool,
    /// The host implements TCP keepalives (options 38 and 39).
    pub tcp_keepalive: bool,
    /// The host performs router discovery (options 31 and 32).
    pub router_discovery: bool,
    /// The interface supports IP multicast (option 32).
    pub multicast: bool,
    /// The TCP keepalive interval, at least 7200 seconds (RFC 1122 section
    /// 4.2.3.6).
    pub keepalive_interval_seconds: u32,
}

impl HostContext {
    /// Every capability present and the shortest keepalive interval, two
    /// hours (the spec's default `Context`).
    pub const STANDARD: Self = Self {
        ethernet: true,
        tcp_keepalive: true,
        router_discovery: true,
        multicast: true,
        keepalive_interval_seconds: 7200,
    };
}

/// The client identifier the client sends (option 61, RFC 2132 section
/// 9.14).
#[derive(Clone, Copy, Debug)]
pub enum ClientId {
    /// None: servers know the client by 'chaddr' (RFC 2131 section 4.2).
    Absent,
    /// 'htype' followed by the hardware address: "it MAY consist of a
    /// hardware type and hardware address" (RFC 2132 section 9.14).
    Hardware,
    /// These octets of the values arena.
    Octets(Span),
}

/// The interface's fixed configuration (`ClientConfig`). Its octets
/// (identifiers, lists, parameter values) are spans of the values arena
/// ([`Memory::Values`]), its explicit fallback parameters the rows of the
/// defaults arena, and the vendor classes it recognizes the spans in the
/// vendors arena; all are read in place for the client's whole life. The
/// client's fallback parameters are the explicit ones followed by the Host
/// Requirements defaults for `host` whose codes those lack
/// (`ClientConfig.fallback`). Retransmission uses the recommended backoff:
/// 4, 8, 16, 32 and then 64 seconds, each with up to a second of uniform
/// jitter either way (RFC 2131 section 4.1).
#[derive(Clone, Copy, Debug)]
pub struct ClientConfig {
    pub htype: u8,
    /// The length of the hardware address, at most 16 (RFC 2131 section
    /// 2, 'hlen').
    pub hlen: u8,
    /// The hardware address: its first `hlen` octets (RFC 2131 section 2,
    /// 'chaddr').
    pub chaddr: [u8; 16],
    pub client_id: ClientId,
    pub prl: Option<Span>,
    pub vendor_class: Option<Span>,
    pub requested_ip: Option<u32>,
    pub requested_lease: Option<Duration>,
    pub known_server: Option<u32>,
    pub maximum_size: u16,
    pub can_receive_unconfigured_unicast: bool,
    /// The capabilities that decide the Host Requirements defaults.
    pub host: HostContext,
    /// The servers whose offers are acceptable, four big-endian octets
    /// each; `None` for any server.
    pub acceptable_servers: Option<Span>,
    /// The codes an acceptable offer carries, one octet each.
    pub required_offer_parameters: Span,
    pub minimum_offer_lease: Duration,
    pub collect_milliseconds: u64,
    pub request_attempts: u64,
    pub reboot_fallback: bool,
    pub transaction_identifiers: XidPolicy,
    pub retransmission_identifiers: XidPolicy,
    /// The shortest lease the client binds: a DHCPACK's shorter lease is
    /// raised to it, as dhcpcd's `dhcp_bind` raises one below
    /// `DHCP_MIN_LEASE` ([`LEASE_SECONDS_MIN`]). An infinite lease stays
    /// infinite.
    pub lease_seconds_min: u32,
    /// The longest wait a run of DHCPNAKs adds before the next
    /// DHCPDISCOVER: the first DHCPNAK adds none, the next one second, and
    /// each after it twice the one before, up to this; a DHCPACK starts
    /// the run again (dhcpcd's `nakoff` and `NAKOFF_MAX`,
    /// [`NAK_BACKOFF_MILLISECONDS_MAX`]). The wait comes before the RFC
    /// 2131 section 4.4.1 one to ten seconds every restart takes.
    pub nak_backoff_milliseconds_max: u64,
}

/// dhcpcd's `DHCP_MIN_LEASE` (src/dhcp.c): 20 seconds, the default
/// [`ClientConfig::lease_seconds_min`].
pub const LEASE_SECONDS_MIN: u32 = 20;

/// dhcpcd's `NAKOFF_MAX` (src/dhcp.c): 60 seconds, the default
/// [`ClientConfig::nak_backoff_milliseconds_max`].
pub const NAK_BACKOFF_MILLISECONDS_MAX: u64 = 60_000;

/// The wait after the DHCPNAK that follows one whose wait was `wait`
/// milliseconds: one second after none, else twice `wait`, at most `max`.
const fn nak_backoff_next(wait: u64, max: u64) -> u64 {
    let next = if wait == 0 {
        1000
    } else if wait > max / 2 {
        max
    } else {
        2 * wait
    };
    if next > max { max } else { next }
}

/// `lease` raised to at least `min` seconds; infinity stays.
const fn lease_at_least(lease: Duration, min: u32) -> Duration {
    match lease {
        Duration::Seconds(n) => {
            if n < min {
                Duration::Seconds(min)
            } else {
                Duration::Seconds(n)
            }
        }
        Duration::Infinity => Duration::Infinity,
    }
}

/// What a due timer does (`TimerKind`), in priority order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Timer {
    Expire,
    CandidateExpire,
    Rebind,
    Renew,
    Choose,
    Start,
    Retry,
    GiveUp,
}

/// What a send is for (`ClientSend`), with the values it uses.
#[derive(Clone, Copy)]
enum Kind {
    Discover,
    /// The chosen offer's transaction identifier, server and address.
    Select(u32, u32, u32),
    Reboot(u32),
    /// The lease's address and server.
    Renew(u32, u32),
    Rebind(u32),
    Inform(u32),
    Decline(u32, u32),
    Release(u32, u32),
}

/// What a retransmission sends, and how the next one is timed: by the
/// backoff (RFC 2131 section 4.1), or halfway to a target (section 4.4.5).
#[derive(Clone, Copy)]
enum Resend {
    Backoff(Kind),
    Renewal(Kind, Option<u64>),
    Nothing,
}

/// The option values of a server message the client acts on.
#[derive(Clone, Copy)]
struct Facts {
    server_id: Option<u32>,
    lease_time: Option<Duration>,
    renewal: Option<Duration>,
    rebinding: Option<Duration>,
    /// The message's own subnet mask (option 1), when it is a
    /// configuration parameter.
    mask: Option<u32>,
}

/// A lease's timers from a server message (`leaseFrom`), before its
/// configuration is set.
#[derive(Clone, Copy)]
struct Times {
    server: u32,
    t1: Option<u64>,
    t2: Option<u64>,
    expires: Option<u64>,
}

/// Every arena of one client, named by one type.
pub trait Memory: Sized {
    /// The configuration's octets, which its spans name: a byte arena.
    type Values: AsRef<[u8]> + AsMut<[u8]>;
    /// The explicit fallback parameters, each with a configuration code
    /// (RFC 2132 sections 3 to 8), the first of the client's fallback
    /// parameters ([`Client::fallback`]): a table arena.
    type Defaults: AsRef<[Parameter]> + AsMut<[Parameter]>;
    /// The vendor classes the client recognizes (RFC 2132 section 8.4),
    /// spans of the values arena: a table arena.
    type Vendors: AsRef<[Span]> + AsMut<[Span]>;
    /// Where an option value split over several instances is joined (RFC
    /// 3396 section 7): a byte arena.
    type Scratch: AsRef<[u8]> + AsMut<[u8]>;
}

/// What a configuration needs: octets in each byte arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    pub scratch_bytes: usize,
}

/// What `config` needs. A joined value is never longer than the message
/// it is read from, and the client reads every message the codec decodes,
/// so the scratch arena takes the longest one, whatever the configuration.
#[must_use]
pub const fn layout(config: &ClientConfig) -> Layout {
    let _ = config;
    Layout {
        scratch_bytes: dhcp::MAX_MESSAGE,
    }
}

/// One value of each arena of `M`, handed to the client once: the
/// configuration's (`values`, `defaults` and `vendors`, written by the
/// caller) and the client's working memory (`scratch`).
pub struct Arenas<M: Memory> {
    pub values: M::Values,
    pub defaults: M::Defaults,
    pub vendors: M::Vendors,
    pub scratch: M::Scratch,
}

impl<M: Memory> Clone for Arenas<M>
where
    M::Values: Clone,
    M::Defaults: Clone,
    M::Vendors: Clone,
    M::Scratch: Clone,
{
    fn clone(&self) -> Self {
        Self {
            values: self.values.clone(),
            defaults: self.defaults.clone(),
            vendors: self.vendors.clone(),
            scratch: self.scratch.clone(),
        }
    }
}

/// The client of one interface. Hot fields first; the configuration, the
/// index of the message in hand and the arena split option values are
/// joined in come last.
pub struct Client<B, M: Memory, const OFFERS: usize, const OUT: usize> {
    now: u64,
    next_at: Option<u64>,
    choose_at: Option<u64>,
    phase: Phase,
    xid: u32,
    last_xid: Option<u32>,
    entropy_index: u64,
    tries: u64,
    started_at: u64,
    request_at: u64,
    discover_secs: u16,
    discover_destination: u32,
    known_tried: bool,
    discover_sent: bool,
    /// A DHCPNAK has refused a remembered address. It stays set: RFC 2131
    /// section 3.2 step 3, "If the client receives a DHCPNAK message, it
    /// cannot reuse its remembered network address", and the client keeps
    /// no list of the addresses refused, so it never reboots again.
    reboot_rejected: bool,
    /// The wait, in milliseconds, the next DHCPNAK adds before the client
    /// starts again (dhcpcd's `nakoff`).
    nak_backoff_ms: u64,
    inform_address: Option<u32>,
    previous_address: Option<u32>,
    offer_count: usize,
    lease: Option<Lease<B>>,
    candidate: Option<Lease<B>>,
    chosen: Option<Offer<B>>,
    remembered: Option<Lease<B>>,
    releasing: Option<Lease<B>>,
    /// The count of queued outputs up to and including the newest
    /// DHCPRELEASE, 0 when none is queued. The newest is for the
    /// `releasing` address and the queue is first in, first out, so a
    /// DHCPRELEASE for that address is queued exactly when this is not 0
    /// (`releaseQueued`, RFC 2131 section 4.4.6).
    release_ahead: usize,
    offers: [Option<Offer<B>>; OFFERS],
    outputs: Queue<Output<B>, OUT>,
    config: ClientConfig,
    /// The codes of [`CATALOG`] whose Host Requirements default for the
    /// configuration's host is a fallback parameter: the host gives it a
    /// value and no explicit default has its code (`ClientConfig.fallback`).
    host_rows: Codes,
    /// A fallback parameter is a broadcast address (option 28).
    fallback_broadcast: bool,
    /// The first fallback parameter with code 1, when it is an address.
    fallback_mask: Option<u32>,
    index: dhcp::Index,
    arenas: Arenas<M>,
}

impl<B: Clone, M: Memory, const OFFERS: usize, const OUT: usize> Clone for Client<B, M, OFFERS, OUT>
where
    Arenas<M>: Clone,
{
    fn clone(&self) -> Self {
        Self {
            now: self.now,
            next_at: self.next_at,
            choose_at: self.choose_at,
            phase: self.phase,
            xid: self.xid,
            last_xid: self.last_xid,
            entropy_index: self.entropy_index,
            tries: self.tries,
            started_at: self.started_at,
            request_at: self.request_at,
            discover_secs: self.discover_secs,
            discover_destination: self.discover_destination,
            known_tried: self.known_tried,
            discover_sent: self.discover_sent,
            reboot_rejected: self.reboot_rejected,
            nak_backoff_ms: self.nak_backoff_ms,
            inform_address: self.inform_address,
            previous_address: self.previous_address,
            offer_count: self.offer_count,
            lease: fictionet_core::clone_option(&self.lease),
            candidate: fictionet_core::clone_option(&self.candidate),
            chosen: fictionet_core::clone_option(&self.chosen),
            remembered: fictionet_core::clone_option(&self.remembered),
            releasing: fictionet_core::clone_option(&self.releasing),
            release_ahead: self.release_ahead,
            offers: core::array::from_fn(|at| fictionet_core::clone_option(&self.offers[at])),
            outputs: self.outputs.clone(),
            config: self.config,
            host_rows: self.host_rows,
            fallback_broadcast: self.fallback_broadcast,
            fallback_mask: self.fallback_mask,
            index: self.index.clone(),
            arenas: self.arenas.clone(),
        }
    }
}

/// Element equality for [`same`].
trait Same {
    fn same(&self, other: &Self) -> bool;
}

impl Same for u8 {
    fn same(&self, other: &Self) -> bool {
        *self == *other
    }
}

impl Same for u16 {
    fn same(&self, other: &Self) -> bool {
        *self == *other
    }
}

impl Same for u32 {
    fn same(&self, other: &Self) -> bool {
        *self == *other
    }
}

impl Same for (u32, u32) {
    fn same(&self, other: &Self) -> bool {
        (self.0 == other.0) & (self.1 == other.1)
    }
}

/// Whether `a` and `b` hold the same elements.
fn same<T: Same>(a: &[T], b: &[T]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut equal = true;
    let mut i = 0;
    while i < a.len() {
        equal &= a[i].same(&b[i]);
        i += 1;
    }
    equal
}

/// Whether `span` lies in `values`.
fn inside(values: &[u8], span: Span) -> bool {
    if span.start > values.len() {
        return false;
    }
    span.length <= values.len() - span.start
}

/// The octets of `span` in `values`, none when it does not lie there
/// ([`Client::new`] refuses a configuration with such a span).
fn span_octets(values: &[u8], span: Span) -> &[u8] {
    if inside(values, span) {
        &values[span.start..span.start + span.length]
    } else {
        &values[..0]
    }
}

/// Whether the big-endian four-octet words of `list` hold `x`, stopping
/// at the first match.
fn contains(list: &[u8], x: u32) -> bool {
    let mut at = 0;
    while at + 4 <= list.len() {
        if values::be32(list, at) == x {
            return true;
        }
        at += 4;
    }
    false
}

/// Whether one of the spans `list` of `values` holds the same octets as
/// `x`.
fn listed(values: &[u8], list: &[Span], x: &[u8]) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < list.len() {
        found |= same(span_octets(values, list[i]), x);
        i += 1;
    }
    found
}

/// The hardware address: the first `hlen` octets of 'chaddr'.
fn hardware(config: &ClientConfig) -> &[u8] {
    let n = config.hlen as usize;
    if n <= 16 {
        &config.chaddr[..n]
    } else {
        &config.chaddr
    }
}

/// Whether `x` is the client identifier the configuration sends.
fn identifier_is(config: &ClientConfig, values: &[u8], x: &[u8]) -> bool {
    match config.client_id {
        ClientId::Absent => false,
        ClientId::Octets(id) => same(span_octets(values, id), x),
        ClientId::Hardware => {
            if x.len() == 0 {
                return false;
            }
            (x[0] == config.htype) & same(hardware(config), &x[1..])
        }
    }
}

/// The row of the first fallback parameter with code `code`, or the count
/// of fallback parameters when none has it.
fn fallback_row(fallback: &[Parameter], code: u8) -> usize {
    let count = fallback.len();
    let mut found = count;
    let mut i = 0;
    while i < count {
        if fallback[i].code == code {
            found = i;
            i = count;
        } else {
            i += 1;
        }
    }
    found
}

/// The first fallback parameter with code 1, when it is an address.
fn first_mask(fallback: &[Parameter]) -> Option<u32> {
    let row = fallback_row(fallback, 1);
    if row >= fallback.len() {
        return None;
    }
    match &fallback[row].value {
        Value::Addr(mask) => Some(*mask),
        _ => None,
    }
}

/// The option codes `DhcpHostDefaults.clientDefault` can give a value,
/// in increasing order.
const CATALOG: [u8; 8] = [19, 20, 30, 31, 32, 36, 38, 39];

/// `DhcpHostDefaults.hostRequirement` on the catalog's codes: RFC 1122
/// sections 3.1, 3.3.5, 3.2.2.9, 2.3.3 and 4.2.3.6.
fn host_requirement(host: &HostContext, code: u8) -> Option<Value> {
    match code {
        19 | 20 | 30 | 36 | 39 => Some(Value::Flag(false)),
        38 => Some(Value::U32(host.keepalive_interval_seconds)),
        _ => None,
    }
}

/// `hostRequirement` of `code` as option octets (`DhcpHostDefaults.Value.bytes`):
/// its length and its first octets, length 0 when the code has none.
fn host_requirement_bytes(host: &HostContext, code: u8) -> (usize, [u8; 4]) {
    match code {
        19 | 20 | 30 | 36 | 39 => (1, [0; 4]),
        38 => {
            let n = host.keepalive_interval_seconds;
            (
                4,
                [(n >> 24) as u8, (n >> 16) as u8, (n >> 8) as u8, n as u8],
            )
        }
        _ => (0, [0; 4]),
    }
}

/// `DhcpHostDefaults.clientDefault` on the catalog's codes, as an option
/// value (`defaultParameter`): the RFC 1122 defaults the host's
/// capabilities apply to, and router discovery (RFC 1256 section 5.1).
fn client_default(host: &HostContext, code: u8) -> Option<Value> {
    match code {
        36 => {
            if host.ethernet {
                host_requirement(host, code)
            } else {
                None
            }
        }
        38 | 39 => {
            if host.tcp_keepalive {
                host_requirement(host, code)
            } else {
                None
            }
        }
        31 => {
            if host.router_discovery {
                Some(Value::Flag(true))
            } else {
                None
            }
        }
        32 => {
            if host.router_discovery {
                if host.multicast {
                    Some(Value::Addr(0xe000_0002))
                } else {
                    Some(Value::Addr(0xffff_ffff))
                }
            } else {
                None
            }
        }
        _ => host_requirement(host, code),
    }
}

/// The host rows of `ClientConfig.fallback`: each code of the catalog
/// whose Host Requirements default `host` has, when `defaults` lacks it.
fn catalog_rows(defaults: &[Parameter], host: &HostContext) -> Codes {
    let mut rows = Codes::NONE;
    let mut i = 0;
    while i < CATALOG.len() {
        let code = CATALOG[i];
        if fallback_row(defaults, code) >= defaults.len() {
            match client_default(host, code) {
                Some(_) => rows.add(code),
                None => {}
            }
        }
        i += 1;
    }
    rows
}

/// Whether every parameter has a configuration code.
fn configuration_codes(parameters: &[Parameter]) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < parameters.len() {
        all &= configuration_code(parameters[i].code);
        i += 1;
    }
    all
}

/// `retryCenter`: 4, 8, 16, 32 and then 64 seconds.
fn retry_center(attempt: u64) -> u64 {
    match attempt {
        0 => 4000,
        1 => 8000,
        2 => 16000,
        3 => 32000,
        _ => 64000,
    }
}

/// A uniform draw from `0..=upper`, kept in range whatever the source does.
fn draw<E: Entropy>(entropy: &E, index: u64, upper: u64) -> u64 {
    let x = entropy.bounded(index, upper);
    if x > upper { upper } else { x }
}

/// The hardware address and client identifier of `ClientConfig.Sound`
/// (RFC 2131 sections 2 and 4.2, RFC 2132 section 9.14): at most 16
/// octets of hardware address; without one, a client identifier and no
/// unicast before configuration; a client identifier of at least two
/// octets.
fn identity_sound(config: &ClientConfig) -> bool {
    let hardware = config.hlen as usize;
    let identifier = match config.client_id {
        ClientId::Octets(id) => id.length >= 2,
        ClientId::Hardware => hardware != 0,
        ClientId::Absent => hardware != 0,
    };
    let unicast = config.can_receive_unconfigured_unicast;
    (hardware <= 16) & identifier & ((hardware != 0) | !unicast)
}

/// Fresh transactions draw or count their identifiers; reusing one is
/// only for retransmissions (RFC 2131 section 4.1).
fn fresh_identifiers(policy: XidPolicy) -> bool {
    match policy {
        XidPolicy::Reuse => false,
        XidPolicy::Random => true,
        XidPolicy::Sequential => true,
    }
}

/// A requested lease time fits the option: 0xffffffff means infinity
/// (RFC 2132 section 9.2).
fn lease_request_sound(lease: Option<Duration>) -> bool {
    match lease {
        Some(Duration::Seconds(n)) => n != 0xffff_ffff,
        Some(Duration::Infinity) => true,
        None => true,
    }
}

/// The fallback part of `ClientConfig.Sound`: a keepalive interval of at
/// least two hours (RFC 1122 section 4.2.3.6) and a configuration code for
/// every explicit default (RFC 2132 sections 3 to 8). The machine limit:
/// the defaults and the catalog's rows together fit a `usize` count.
fn fallback_sound(config: &ClientConfig, defaults: &[Parameter]) -> bool {
    let keepalive = config.host.keepalive_interval_seconds >= 7200;
    let room = defaults.len() <= usize::MAX - CATALOG.len();
    keepalive & room & configuration_codes(defaults)
}

/// The octets of a list value: `span` lies in `values` and holds whole
/// elements of `width` octets.
fn list_inside(values: &[u8], span: Span, width: usize) -> bool {
    inside(values, span) & (span.length % width == 0)
}

/// Whether an optional span lies in `values`.
fn maybe_inside(values: &[u8], span: Option<Span>) -> bool {
    match span {
        Some(s) => inside(values, s),
        None => true,
    }
}

/// Whether the octets of `value` lie in `values`.
fn value_inside(values: &[u8], value: Value) -> bool {
    match value {
        Value::Addrs(s) => list_inside(values, s, 4),
        Value::AddrPairs(s) => list_inside(values, s, 8),
        Value::U16s(s) => list_inside(values, s, 2),
        Value::Text(s) => inside(values, s),
        Value::Opaque(s) => inside(values, s),
        _ => true,
    }
}

/// The machine part of soundness: every span of the configuration lies
/// in the values arena, a list's holding whole elements.
fn spans_inside(
    config: &ClientConfig,
    values: &[u8],
    defaults: &[Parameter],
    vendors: &[Span],
) -> bool {
    let id = match config.client_id {
        ClientId::Octets(span) => inside(values, span),
        ClientId::Hardware => true,
        ClientId::Absent => true,
    };
    let servers = match config.acceptable_servers {
        Some(span) => list_inside(values, span, 4),
        None => true,
    };
    let mut all = id
        & servers
        & maybe_inside(values, config.prl)
        & maybe_inside(values, config.vendor_class)
        & inside(values, config.required_offer_parameters);
    let mut i = 0;
    while i < defaults.len() {
        all &= value_inside(values, defaults[i].value);
        i += 1;
    }
    let mut j = 0;
    while j < vendors.len() {
        all &= inside(values, vendors[j]);
        j += 1;
    }
    all
}

/// Whether a parameter request list is one every message may carry: at
/// least one code, none of them pad (0) or end (255) (RFC 2132 section
/// 9.8: "Its minimum length is 1", "each octet is a valid DHCP option
/// code"), and one that a DHCPINFORM sent before any DHCPDISCOVER keeps
/// when it leaves out 51, 58 and 59 (RFC 2131 section 4.4.3).
#[must_use]
pub fn request_list_sound(codes: &[u8]) -> bool {
    let mut framing = false;
    let mut kept = false;
    let mut i = 0;
    while i < codes.len() {
        let c = codes[i];
        framing |= (c == 0) | (c == 255);
        kept |= (c != 51) & (c != 58) & (c != 59);
        i += 1;
    }
    kept & !framing
}

/// Whether the option values the configuration sends are valid: its
/// parameter request list ([`request_list_sound`]) and a vendor class
/// identifier of at least one octet (RFC 2132 section 9.13: "its minimum
/// length is 1").
fn values_sound(config: &ClientConfig, values: &[u8]) -> bool {
    let prl = match config.prl {
        Some(span) => request_list_sound(span_octets(values, span)),
        None => true,
    };
    let vendor = match config.vendor_class {
        Some(span) => span.length != 0,
        None => true,
    };
    prl & vendor
}

/// The octets an option value of `length` octets takes: two more per
/// instance of at most 255 octets (RFC 3396 section 5). A value longer
/// than [`dhcp::MAX_MESSAGE`] counts as one octet past it, which no
/// message holds.
const fn option_octets(length: usize) -> usize {
    if length > dhcp::MAX_MESSAGE {
        return dhcp::MAX_MESSAGE + 1;
    }
    if length == 0 {
        2
    } else {
        length + 2 * ((length - 1) / 255 + 1)
    }
}

/// The octets of the option a configured span becomes, none when absent.
const fn span_option_octets(span: Option<Span>) -> usize {
    match span {
        Some(s) => option_octets(s.length),
        None => 0,
    }
}

/// The longest message the client sends, in octets: the payload of a
/// 576-octet IPv4 datagram after 20 octets of IP header and 8 of UDP. RFC
/// 791 section 3.1: "All hosts must be prepared to accept datagrams of up
/// to 576 octets" and "It is recommended that hosts only send datagrams
/// larger than 576 octets if they have assurance that the destination is
/// prepared to accept the larger datagrams"; a client being configured has
/// no such assurance about the server.
pub const MAX_SEND: usize = 548;

/// Whether every message the client sends fits [`MAX_SEND`] octets. Each takes
/// the 240 octets before the options, option 53 and the client identifier
/// (61), and 'end'. The longest of the rest is a DHCPREQUEST selecting an
/// offer (50, 54, 51 when a lease is requested, 55, 57 and 60) or a
/// DHCPDECLINE (50, 54 and 56 holding "Address in use").
fn sends_fit(config: &ClientConfig) -> bool {
    let id = match config.client_id {
        ClientId::Octets(span) => option_octets(span.length),
        ClientId::Hardware => option_octets(1 + hardware(config).len()),
        ClientId::Absent => 0,
    };
    let lease = match config.requested_lease {
        Some(_) => 6,
        None => 0,
    };
    let select =
        16 + lease + span_option_octets(config.prl) + span_option_octets(config.vendor_class);
    let decline = 28;
    let rest = if select > decline { select } else { decline };
    dhcp::MIN_MESSAGE + 4 + id + rest <= MAX_SEND
}

/// `ClientConfig.Sound` but the offer room, which [`Client::new`] checks
/// on its own and the fallback part; room for six outputs; a collection
/// time and a DHCPNAK backoff within the collection limit; and every message
/// the client sends fitting [`MAX_SEND`] octets.
#[must_use]
pub fn sound(config: &ClientConfig, out: usize) -> bool {
    // RFC 2131 section 4.4.4: a known server is "the address of a DHCP
    // server" the client may unicast to, a host address.
    let known = match config.known_server {
        Some(s) => host_address(s),
        None => true,
    };
    identity_sound(config)
        & known
        & sends_fit(config)
        & (config.maximum_size >= 576)
        & (config.request_attempts != 0)
        & fresh_identifiers(config.transaction_identifiers)
        & (config.collect_milliseconds <= LIMIT)
        & (config.nak_backoff_milliseconds_max <= LIMIT)
        & lease_request_sound(config.requested_lease)
        & (out >= 6)
}

impl<B: AsRef<[u8]> + Clone, M: Memory, const OFFERS: usize, const OUT: usize>
    Client<B, M, OFFERS, OUT>
{
    /// A stopped client on `config`, its memory `arenas`, or `None` when
    /// the configuration is not sound, there is no room for an offer or for
    /// six outputs, or an arena is shorter than [`layout`] says.
    pub fn new(config: ClientConfig, arenas: Arenas<M>) -> Option<Self> {
        if OFFERS == 0 {
            return None;
        }
        if !sound(&config, OUT) {
            return None;
        }
        let defaults = arenas.defaults.as_ref();
        if !fallback_sound(&config, defaults) {
            return None;
        }
        if !spans_inside(
            &config,
            arenas.values.as_ref(),
            defaults,
            arenas.vendors.as_ref(),
        ) {
            return None;
        }
        if !values_sound(&config, arenas.values.as_ref()) {
            return None;
        }
        let need = layout(&config);
        if arenas.scratch.as_ref().len() < need.scratch_bytes {
            return None;
        }
        let host_rows = catalog_rows(defaults, &config.host);
        // Codes 28 and 1 are not in the catalog: only an explicit default
        // has them.
        let fallback_broadcast = fallback_row(defaults, 28) < defaults.len();
        let fallback_mask = first_mask(defaults);
        Some(Self {
            now: 0,
            next_at: None,
            choose_at: None,
            phase: Phase::Stopped,
            xid: 0,
            last_xid: None,
            entropy_index: 0,
            tries: 0,
            started_at: 0,
            request_at: 0,
            discover_secs: 0,
            discover_destination: BROADCAST,
            known_tried: false,
            discover_sent: false,
            reboot_rejected: false,
            nak_backoff_ms: 0,
            inform_address: None,
            previous_address: None,
            offer_count: 0,
            lease: None,
            candidate: None,
            chosen: None,
            remembered: None,
            releasing: None,
            release_ahead: 0,
            offers: core::array::from_fn(|_| None),
            outputs: Queue::new(),
            config,
            host_rows,
            fallback_broadcast,
            fallback_mask,
            index: dhcp::Index::new(),
            arenas,
        })
    }

    /// The current phase.
    pub fn phase(&self) -> Phase {
        self.phase
    }

    /// The client's clock, in milliseconds since it was made.
    pub fn now(&self) -> u64 {
        self.now
    }

    /// The address of the lease in use, if any.
    pub fn address(&self) -> Option<u32> {
        match &self.lease {
            Some(l) => Some(l.configuration.address),
            None => None,
        }
    }

    /// The addresses the host may use now (`ClientState.addresses`, RFC
    /// 2131 sections 4.4.5 and 4.4.6): the bound lease's, and a released
    /// address while its DHCPRELEASE is still queued and its lease has not
    /// expired, so the host can still send that DHCPRELEASE from it.
    pub fn addresses(&self) -> Addresses {
        let releasing = match &self.releasing {
            Some(l) => {
                if (self.release_ahead > 0) & !reached(self.now, l.expires) {
                    Some(l.configuration.address)
                } else {
                    None
                }
            }
            None => None,
        };
        Addresses {
            bound: self.address(),
            releasing,
        }
    }

    /// The count of queued outputs.
    pub fn queued(&self) -> usize {
        self.outputs.len()
    }

    /// The earliest moment, on the client's clock, at which a timer is due
    /// with no new input (`timerKind` has a value). `None` when no timer
    /// can become due. Each deadline counts only under the guard `timerKind`
    /// puts on it: T1 only while BOUND, T2 only while BOUND or RENEWING
    /// (RFC 2131 section 4.4.5), the retransmission and choice moments only
    /// with no candidate lease being checked.
    pub fn wake(&self) -> Option<u64> {
        let w = self.lease_wake();
        let at = match &self.candidate {
            Some(l) => Time::earliest(w, moment(l.expires)),
            None => Time::earliest(w, self.idle_wake()),
        };
        match at {
            Some(Time(t)) => Some(t),
            None => None,
        }
    }

    /// The lease's deadlines `timerKind` acts on in the current phase:
    /// expiry always, T2 while BOUND or RENEWING, T1 while BOUND.
    fn lease_wake(&self) -> Option<Time> {
        match &self.lease {
            Some(l) => match self.phase {
                Phase::Bound => Time::earliest(
                    Time::earliest(moment(l.expires), moment(l.t2)),
                    moment(l.t1),
                ),
                Phase::Renewing => Time::earliest(moment(l.expires), moment(l.t2)),
                _ => moment(l.expires),
            },
            None => None,
        }
    }

    /// The choice and retransmission moments `timerKind` acts on with no
    /// candidate lease: the choice only while SELECTING with an offer, the
    /// retransmission moment in every phase that has a timer for it.
    fn idle_wake(&self) -> Option<Time> {
        match self.phase {
            Phase::Selecting => {
                if self.offer_count > 0 {
                    Time::earliest(moment(self.choose_at), moment(self.next_at))
                } else {
                    moment(self.next_at)
                }
            }
            Phase::Bound => None,
            Phase::Informed => None,
            Phase::Stopped => None,
            _ => moment(self.next_at),
        }
    }

    /// The configuration in use.
    pub const fn config(&self) -> &ClientConfig {
        &self.config
    }

    /// The configuration's octets, which its spans name.
    pub fn values(&self) -> &[u8] {
        self.arenas.values.as_ref()
    }

    /// The octets of `span` of the values arena (none past its end).
    pub fn octets(&self, span: Span) -> &[u8] {
        span_octets(self.arenas.values.as_ref(), span)
    }

    /// The count of fallback parameters ([`Client::fallback`]).
    pub fn fallback_count(&self) -> usize {
        let mut count = self.arenas.defaults.as_ref().len();
        let mut i = 0;
        while i < CATALOG.len() {
            if self.host_rows.has(CATALOG[i]) {
                count += 1;
            }
            i += 1;
        }
        count
    }

    /// The fallback parameter at `row`, `None` from
    /// [`Client::fallback_count`] on. The fallback parameters are the
    /// configuration's explicit defaults, then the Host Requirements
    /// defaults whose codes they lack, in the catalog's order
    /// (`ClientConfig.fallback`). A configuration lists the ones its
    /// source message does not cover.
    pub fn fallback(&self, row: usize) -> Option<Parameter> {
        let defaults = self.arenas.defaults.as_ref();
        let explicit = defaults.len();
        if row < explicit {
            return Some(defaults[row]);
        }
        let mut left = row - explicit;
        let mut i = 0;
        while i < CATALOG.len() {
            let code = CATALOG[i];
            if self.host_rows.has(code) {
                if left == 0 {
                    return match client_default(&self.config.host, code) {
                        Some(value) => Some(Parameter { code, value }),
                        None => None,
                    };
                }
                left -= 1;
            }
            i += 1;
        }
        None
    }

    /// Whether every counter is below [`LIMIT`].
    fn within(&self) -> bool {
        (self.now <= LIMIT) & (self.entropy_index <= LIMIT) & (self.tries <= LIMIT)
    }

    /// `ClientOutputRoom`: room for one action and the reserved slots
    /// (`len + 6 <= OUT`, tested without an addition that could overflow).
    fn output_room(&self) -> bool {
        OUT >= 6 && self.outputs.len() <= OUT - 6
    }

    /// `ClientRoom`: output room, and room for an offer while selecting.
    fn room(&self) -> bool {
        if !self.output_room() {
            return false;
        }
        match self.phase {
            Phase::Selecting => self.offer_count < OFFERS,
            _ => true,
        }
    }

    fn push(&mut self, output: Output<B>) {
        // The output bound (`ClientOutputBound.output_bounded`) keeps the
        // queue below `OUT`, so the push never refuses.
        let _ = self.outputs.push(output);
    }

    fn notice(&mut self, notice: Notice<B>) {
        self.push(Output::Notice(notice));
    }

    /// `elapsedSeconds`: seconds since the process started, zero when they
    /// do not fit.
    fn elapsed(&self) -> u16 {
        let since = if self.now >= self.started_at {
            self.now - self.started_at
        } else {
            0
        };
        let seconds = since / 1000;
        if seconds <= 65535 { seconds as u16 } else { 0 }
    }

    /// `clientMessage` and `clientDestination`.
    fn message(&self, kind: Kind) -> Send {
        let base_broadcast =
            !self.config.can_receive_unconfigured_unicast | (self.config.hlen == 0);
        let known = if self.known_tried {
            BROADCAST
        } else {
            match self.config.known_server {
                Some(s) => s,
                None => BROADCAST,
            }
        };
        let mut send = Send {
            kind: SendType::Request,
            xid: self.xid,
            secs: self.elapsed(),
            broadcast: base_broadcast,
            ciaddr: 0,
            server_id: None,
            requested_ip: None,
            lease_time: None,
            prl: Prl::Configured,
            extras: true,
            diagnostic: Diagnostic::None,
            source: 0,
            destination: known,
            link_broadcast: false,
        };
        match kind {
            Kind::Discover => {
                send.kind = SendType::Discover;
                send.requested_ip = self.config.requested_ip;
                send.lease_time = self.config.requested_lease;
            }
            Kind::Select(xid, server, address) => {
                if self.tries == 1 {
                    send.xid = xid;
                }
                send.secs = self.discover_secs;
                send.server_id = Some(server);
                send.requested_ip = Some(address);
                send.lease_time = self.config.requested_lease;
                send.destination = if (self.tries > 1) & self.known_tried {
                    BROADCAST
                } else {
                    self.discover_destination
                };
            }
            Kind::Reboot(address) => {
                send.requested_ip = Some(address);
                send.lease_time = self.config.requested_lease;
            }
            Kind::Renew(address, server) => {
                send.ciaddr = address;
                send.broadcast = false;
                send.lease_time = self.config.requested_lease;
                send.source = address;
                send.destination = server;
            }
            Kind::Rebind(address) => {
                send.ciaddr = address;
                send.broadcast = false;
                send.lease_time = self.config.requested_lease;
                send.source = address;
                send.destination = BROADCAST;
            }
            Kind::Inform(address) => {
                send.kind = SendType::Inform;
                send.ciaddr = address;
                send.broadcast = false;
                send.prl = if self.discover_sent {
                    Prl::Configured
                } else {
                    Prl::Filtered
                };
                send.source = address;
            }
            Kind::Decline(address, server) => {
                send.kind = SendType::Decline;
                send.secs = 0;
                send.broadcast = false;
                send.server_id = Some(server);
                send.requested_ip = Some(address);
                send.prl = Prl::Omitted;
                send.extras = false;
                send.diagnostic = Diagnostic::InUse;
                send.destination = BROADCAST;
            }
            Kind::Release(address, server) => {
                send.kind = SendType::Release;
                send.secs = 0;
                send.broadcast = false;
                send.ciaddr = address;
                send.server_id = Some(server);
                send.prl = Prl::Omitted;
                send.extras = false;
                send.diagnostic = Diagnostic::Released;
                send.source = address;
                send.destination = server;
            }
        }
        send.link_broadcast = send.destination == BROADCAST;
        send
    }

    /// `emitClient`.
    fn emit(&mut self, kind: Kind) {
        let send = self.message(kind);
        match kind {
            Kind::Discover => self.discover_sent = true,
            _ => {}
        }
        self.push(Output::Send(send));
    }

    /// `emitClient` for a message whose 'xid' the client selected for it
    /// alone (RFC 2131 Table 5: DHCPDECLINE and DHCPRELEASE).
    fn emit_selected(&mut self, kind: Kind, xid: u32) {
        let mut send = self.message(kind);
        send.xid = xid;
        self.push(Output::Send(send));
    }

    /// `scheduleRetry`: the recommended backoff, sampled now.
    fn schedule_retry<E: Entropy>(&mut self, entropy: &E) {
        let attempt = if self.tries == 0 { 0 } else { self.tries - 1 };
        let jitter = draw(entropy, self.entropy_index, 2000);
        self.next_at = Some(self.now + retry_center(attempt) - 1000 + jitter);
        self.entropy_index += 1;
    }

    /// `scheduleRenewal`: halfway to `target`, at least a minute. With no
    /// target (a lease that never ends) the recommended backoff.
    fn schedule_renewal<E: Entropy>(&mut self, entropy: &E, target: Option<u64>) {
        match target {
            None => self.schedule_retry(entropy),
            Some(t) => {
                let half = if t >= self.now { (t - self.now) / 2 } else { 0 };
                let wait = if half >= 60000 { half } else { 60000 };
                self.next_at = Some(self.now + wait);
            }
        }
    }

    /// Empties the offer table.
    fn clear_offers(&mut self) {
        let mut i = 0;
        while i < OFFERS {
            let _ = self.offers[i].take();
            i += 1;
        }
        self.offer_count = 0;
    }

    /// `restartClient`: stop using the lease and start again after a
    /// random delay. The process start time stays: the next exchange's
    /// first send (`start`, `start_inform`) records its own.
    fn restart<E: Entropy>(&mut self, entropy: &E, delay: u64) {
        let jitter = draw(entropy, self.entropy_index, 9000);
        self.phase = Phase::Init;
        self.next_at = Some(self.now + delay + 1000 + jitter);
        self.entropy_index += 1;
        self.lease = None;
        self.candidate = None;
        self.remembered = None;
        self.chosen = None;
        self.clear_offers();
        self.choose_at = None;
        self.tries = 0;
        self.known_tried = false;
        self.inform_address = None;
    }

    /// `newTransaction`.
    fn new_transaction<E: Entropy>(&mut self, entropy: &E) {
        let xid = self.select_xid(entropy);
        self.xid = xid;
        self.request_at = self.now;
        self.tries = 1;
    }

    /// An 'xid' the client selects (RFC 2131 section 4.1): the next
    /// sequential one after the last it selected since it started, when
    /// identifiers are sequential, else a random word.
    fn select_xid<E: Entropy>(&mut self, entropy: &E) -> u32 {
        let xid = match self.transaction_sequence() {
            Some(previous) => previous.wrapping_add(1),
            None => entropy.word(self.entropy_index),
        };
        self.last_xid = Some(xid);
        self.entropy_index += 1;
        xid
    }

    /// The previous identifier when identifiers are sequential.
    fn transaction_sequence(&self) -> Option<u32> {
        match self.config.transaction_identifiers {
            XidPolicy::Sequential => self.last_xid,
            XidPolicy::Random => None,
            XidPolicy::Reuse => None,
        }
    }

    /// `expireClient`.
    fn expire<E: Entropy>(&mut self, entropy: &E, address: u32) {
        self.previous_address = Some(address);
        self.notice(Notice::StopAddress(address));
        self.restart(entropy, 0);
    }

    /// `startClient`.
    /// Every start draws a new initial 'xid' (RFC 2131 section 4.1: "a
    /// client may choose a different, random initial 'xid' each time the
    /// client is rebooted, and subsequently use sequential 'xid's until the
    /// next reboot").
    fn start<E: Entropy>(&mut self, entropy: &E) {
        self.started_at = self.now;
        self.clear_offers();
        self.choose_at = None;
        self.last_xid = None;
        self.new_transaction(entropy);
        match self.reboot_address() {
            Some(address) => {
                self.phase = Phase::Rebooting;
                self.emit(Kind::Reboot(address));
            }
            None => {
                self.phase = Phase::Selecting;
                self.remembered = None;
                self.discover_secs = 0;
                self.discover_destination = self.known_or_broadcast();
                self.emit(Kind::Discover);
            }
        }
        self.schedule_retry(entropy);
    }

    /// The address a start from INIT-REBOOT asks for again: the remembered
    /// lease's, if there is one.
    fn reboot_address(&self) -> Option<u32> {
        match self.phase {
            Phase::InitReboot => match &self.remembered {
                Some(l) => Some(l.configuration.address),
                None => None,
            },
            _ => None,
        }
    }

    /// The known server, else the limited broadcast address.
    fn known_or_broadcast(&self) -> u32 {
        match self.config.known_server {
            Some(s) => s,
            None => BROADCAST,
        }
    }

    /// `chooseOffer` with the first collected offer. The DHCPREQUEST it sends
    /// is the request a lease is timed from (RFC 2131 sections 4.4.1 and
    /// 4.4.5: "the sum of the time at which the client sent the DHCPREQUEST
    /// message and the duration of the lease"), so its moment is the new
    /// `request_at`, not the DHCPDISCOVER's.
    fn choose<E: Entropy>(&mut self, entropy: &E) {
        let offer = match &self.offers[0] {
            Some(o) => Some(o.clone()),
            None => None,
        };
        let (xid, server, address) = match &offer {
            Some(o) => (
                o.message.reading.header.xid,
                o.server,
                o.message.reading.header.yiaddr,
            ),
            None => (self.xid, 0, 0),
        };
        self.phase = Phase::Requesting;
        self.chosen = offer;
        self.xid = xid;
        self.tries = 1;
        self.request_at = self.now;
        self.choose_at = None;
        self.emit(Kind::Select(xid, server, address));
        self.schedule_retry(entropy);
    }

    /// `beginRenewal`.
    fn begin_renewal<E: Entropy>(&mut self, entropy: &E, rebinding: bool) {
        let (address, server, t2, expires) = match &self.lease {
            Some(l) => (l.configuration.address, l.server, l.t2, l.expires),
            None => (0, 0, None, None),
        };
        let keep_start = match self.phase {
            Phase::Renewing => rebinding,
            _ => false,
        };
        if !keep_start {
            self.started_at = self.now;
        }
        self.phase = if rebinding {
            Phase::Rebinding
        } else {
            Phase::Renewing
        };
        self.new_transaction(entropy);
        if rebinding {
            self.emit(Kind::Rebind(address));
            self.schedule_renewal(entropy, expires);
        } else {
            self.emit(Kind::Renew(address, server));
            self.schedule_renewal(entropy, t2);
        }
    }

    /// The identifier of a retransmission.
    fn retransmission_xid<E: Entropy>(&self, entropy: &E) -> u32 {
        match self.config.retransmission_identifiers {
            XidPolicy::Reuse => self.xid,
            XidPolicy::Random => entropy.word(self.entropy_index),
            XidPolicy::Sequential => self.xid.wrapping_add(1),
        }
    }

    /// The entropy draws a retransmission's identifier takes.
    fn retransmission_draws(&self) -> u64 {
        match self.config.retransmission_identifiers {
            XidPolicy::Reuse => 0,
            XidPolicy::Random => 1,
            XidPolicy::Sequential => 0,
        }
    }

    /// `retryClient`.
    fn retry<E: Entropy>(&mut self, entropy: &E) {
        let xid = self.retransmission_xid(entropy);
        let used = self.retransmission_draws();
        let old_xid = self.xid;
        self.xid = xid;
        self.last_xid = Some(xid);
        self.tries += 1;
        self.known_tried = true;
        self.request_at = self.retry_request_at(old_xid);
        self.entropy_index += used;
        self.retry_send(entropy, old_xid);
    }

    /// When a retransmission's request counts from, `old_xid` being the
    /// identifier before it: whenever a retransmission chooses a new 'xid'
    /// (in SELECTING, REQUESTING, REBOOTING, RENEWING or REBINDING), a reply
    /// carrying that 'xid' cannot predate this send, so the lease origin
    /// moves to `self.now` (RFC 2131 §4.1, §4.4.1, §4.4.2, §4.4.5).
    fn retry_request_at(&self, old_xid: u32) -> u64 {
        match self.phase {
            Phase::Selecting
            | Phase::Requesting
            | Phase::Rebooting
            | Phase::Renewing
            | Phase::Rebinding => self.renewal_origin(old_xid),
            _ => self.request_at,
        }
    }

    /// The origin of a retransmitted renewal: now when its identifier is
    /// new (a DHCPACK with it answers this retransmission), else the
    /// origin it had.
    fn renewal_origin(&self, old_xid: u32) -> u64 {
        if self.xid != old_xid {
            self.now
        } else {
            self.request_at
        }
    }

    /// What a retransmission sends in this phase, and how the next one is
    /// timed.
    fn resend(&self) -> Resend {
        match self.phase {
            Phase::Selecting => Resend::Backoff(Kind::Discover),
            Phase::Requesting => match &self.chosen {
                Some(o) => Resend::Backoff(Kind::Select(
                    o.message.reading.header.xid,
                    o.server,
                    o.message.reading.header.yiaddr,
                )),
                None => Resend::Nothing,
            },
            Phase::Rebooting => match &self.remembered {
                Some(l) => Resend::Backoff(Kind::Reboot(l.configuration.address)),
                None => Resend::Nothing,
            },
            Phase::Renewing => match &self.lease {
                Some(l) => Resend::Renewal(Kind::Renew(l.configuration.address, l.server), l.t2),
                None => Resend::Nothing,
            },
            Phase::Rebinding => match &self.lease {
                Some(l) => Resend::Renewal(Kind::Rebind(l.configuration.address), l.expires),
                None => Resend::Nothing,
            },
            Phase::Informing => match self.inform_address {
                Some(a) => Resend::Backoff(Kind::Inform(a)),
                None => Resend::Nothing,
            },
            _ => Resend::Nothing,
        }
    }

    /// A DISCOVER retransmission with a new identifier carries the seconds
    /// since the start and leaves no offer of the old identifier (RFC 2131
    /// section 4.4.1: an offer whose 'xid' "does not match the 'xid' of the
    /// most recent DHCPDISCOVER message" is discarded); every one goes to
    /// the limited broadcast address.
    fn prepare_discover(&mut self, old_xid: u32) {
        if self.xid != old_xid {
            self.discover_secs = self.elapsed();
            self.clear_offers();
            self.choose_at = None;
        }
        self.discover_destination = BROADCAST;
    }

    /// The send of `retryClient`, by phase.
    fn retry_send<E: Entropy>(&mut self, entropy: &E, old_xid: u32) {
        match self.phase {
            Phase::Selecting => self.prepare_discover(old_xid),
            _ => {}
        }
        match self.resend() {
            Resend::Backoff(kind) => {
                self.emit(kind);
                self.schedule_retry(entropy);
            }
            Resend::Renewal(kind, target) => {
                self.emit(kind);
                self.schedule_renewal(entropy, target);
            }
            Resend::Nothing => self.next_at = None,
        }
    }

    /// `giveUpClient`.
    fn give_up<E: Entropy>(&mut self, entropy: &E) {
        match self.phase {
            Phase::Informing => self.give_up_inform(),
            Phase::Rebooting => {
                if self.may_fall_back() {
                    self.fall_back();
                } else {
                    self.fail(entropy);
                }
            }
            _ => self.fail(entropy),
        }
    }

    /// The INFORM address, 0 when none is set.
    fn inform_or_zero(&self) -> u32 {
        match self.inform_address {
            Some(a) => a,
            None => 0,
        }
    }

    /// An unanswered INFORM ends with the defaults (RFC 2131 section 4.4.3).
    fn give_up_inform(&mut self) {
        let address = self.inform_or_zero();
        self.phase = Phase::Informed;
        self.next_at = None;
        let defaults = self.defaults_configuration(address);
        self.notice(Notice::DefaultsForInform(defaults));
    }

    /// Whether an unanswered reboot may use the remembered lease: allowed
    /// by the configuration, unexpired, and never refused by a DHCPNAK
    /// (RFC 2131 section 3.2).
    fn may_fall_back(&self) -> bool {
        match &self.remembered {
            Some(l) => {
                self.config.reboot_fallback & !reached(self.now, l.expires) & !self.reboot_rejected
            }
            None => false,
        }
    }

    /// A copy of the remembered lease.
    fn remembered_copy(&self) -> Option<Lease<B>> {
        match &self.remembered {
            Some(l) => Some(l.clone()),
            None => None,
        }
    }

    /// Bind to the remembered lease.
    fn fall_back(&mut self) {
        match self.remembered_copy() {
            Some(l) => {
                let configuration = l.configuration.clone();
                self.phase = Phase::Bound;
                self.next_at = None;
                self.notice(Notice::Initialized(configuration));
                self.lease = Some(l);
            }
            None => {}
        }
    }

    /// Give up and start again.
    fn fail<E: Entropy>(&mut self, entropy: &E) {
        self.notice(Notice::FailedAndRestarting);
        self.restart(entropy, 0);
    }

    /// `timerKind`: the due timer, expiry first.
    fn timer(&self) -> Option<Timer> {
        let (expired, t2, t1) = match &self.lease {
            Some(l) => (
                reached(self.now, l.expires),
                reached(self.now, l.t2),
                reached(self.now, l.t1),
            ),
            None => (false, false, false),
        };
        if expired {
            return Some(Timer::Expire);
        }
        let (candidate, candidate_expired) = match &self.candidate {
            Some(l) => (true, reached(self.now, l.expires)),
            None => (false, false),
        };
        if candidate_expired {
            return Some(Timer::CandidateExpire);
        }
        self.timer_after_expiry(candidate, t2, t1)
    }

    /// `timerKind` once neither the lease nor the candidate has expired.
    fn timer_after_expiry(&self, candidate: bool, t2: bool, t1: bool) -> Option<Timer> {
        // RFC 2131 section 4.4.5 and Figure 5: BOUND moves to RENEWING at
        // T1, and only RENEWING moves to REBINDING at T2.
        match self.phase {
            Phase::Bound => {
                if t1 {
                    return Some(Timer::Renew);
                }
            }
            Phase::Renewing => {
                if t2 {
                    return Some(Timer::Rebind);
                }
            }
            _ => {}
        }
        if candidate {
            return None;
        }
        match self.phase {
            Phase::Selecting => {
                if (self.offer_count > 0) & reached(self.now, self.choose_at) {
                    return Some(Timer::Choose);
                }
            }
            _ => {}
        }
        if !reached(self.now, self.next_at) {
            return None;
        }
        self.retry_timer()
    }

    /// `timerKind` when the retransmission moment has come.
    fn retry_timer(&self) -> Option<Timer> {
        match self.phase {
            Phase::Init => Some(Timer::Start),
            Phase::InitReboot => Some(Timer::Start),
            Phase::Requesting => self.retry_or_give_up(),
            Phase::Rebooting => self.retry_or_give_up(),
            Phase::Informing => {
                // RFC 2131 section 4.4.3: "60 seconds or 4 tries", taken at
                // a retransmission moment.
                let due = (self.tries >= 4) | (self.started_at + 60000 <= self.now);
                if due & self.broadcast_tried() {
                    Some(Timer::GiveUp)
                } else {
                    Some(Timer::Retry)
                }
            }
            Phase::Selecting => Some(Timer::Retry),
            Phase::Renewing => Some(Timer::Retry),
            Phase::Rebinding => Some(Timer::Retry),
            Phase::Bound => None,
            Phase::Informed => None,
            Phase::Stopped => None,
        }
    }

    fn retry_or_give_up(&self) -> Option<Timer> {
        if (self.config.request_attempts <= self.tries) & self.broadcast_tried() {
            Some(Timer::GiveUp)
        } else {
            Some(Timer::Retry)
        }
    }

    /// Whether this exchange has sent to the limited broadcast address: the
    /// client gives up only then (RFC 2131 section 4.4.4: "If the client
    /// receives no response to DHCP messages sent to the IP address of a
    /// known DHCP server, the DHCP client reverts to using the IP broadcast
    /// address"). A retransmission always broadcasts (`known_tried`); the
    /// first DHCPREQUEST of REQUESTING goes where the DHCPDISCOVER went, the
    /// first message of the other exchanges to the known server if any.
    fn broadcast_tried(&self) -> bool {
        let first = match self.phase {
            Phase::Requesting => self.discover_destination == BROADCAST,
            _ => match self.config.known_server {
                Some(_) => false,
                None => true,
            },
        };
        self.known_tried | first
    }

    /// One `ClientTimer` step, or `false` when no timer is due or the due
    /// timer waits for room (`ClientPump.done`, `ClientPump.full`).
    fn fire<E: Entropy>(&mut self, entropy: &E) -> bool {
        let timer = match self.timer() {
            None => return false,
            Some(t) => t,
        };
        let address = match &self.lease {
            Some(l) => l.configuration.address,
            None => 0,
        };
        match timer {
            Timer::Expire => self.expire(entropy, address),
            Timer::CandidateExpire => self.restart(entropy, 0),
            Timer::Rebind => self.begin_renewal(entropy, true),
            Timer::Renew => self.begin_renewal(entropy, false),
            _ => return self.fire_ordinary(entropy, timer),
        }
        true
    }

    /// A due timer that needs output room.
    fn fire_ordinary<E: Entropy>(&mut self, entropy: &E, timer: Timer) -> bool {
        if !self.output_room() {
            return false;
        }
        match timer {
            Timer::Choose => self.choose(entropy),
            Timer::Start => self.start(entropy),
            Timer::Retry => self.retry(entropy),
            _ => self.give_up(entropy),
        }
        true
    }

    /// `ClientPump`: run due timers until none is due or the next waits
    /// for room. A timer's effect leaves at most one more timer due (a
    /// remembered lease taken on reboot can be at T1 or T2), so three
    /// rounds always end the pump.
    fn pump<E: Entropy>(&mut self, entropy: &E) {
        let mut rounds = 3u8;
        while rounds > 0 {
            if self.fire(entropy) {
                rounds -= 1;
            } else {
                rounds = 0;
            }
        }
    }

    /// Where option `code` of `message` is, `message` being the one the
    /// index was built from. A value split over several instances is
    /// joined into the scratch arena.
    fn locate(&mut self, message: &Received<B>, code: u8) -> dhcp::Located {
        if !self.index.has(code) {
            return dhcp::Located::Absent;
        }
        let bytes = message.payload.as_ref();
        let overload = message.reading.overload;
        let scratch = self.arenas.scratch.as_mut();
        dhcp::locate(bytes, overload, &self.index, code, scratch)
    }

    /// A four-octet option as a number (`Message.addrOpt`).
    fn word(&mut self, message: &Received<B>, code: u8) -> Option<u32> {
        match self.locate(message, code) {
            dhcp::Located::At(at, 4) => Some(values::be32(message.payload.as_ref(), at)),
            dhcp::Located::Held(4) => Some(values::be32(self.arenas.scratch.as_ref(), 0)),
            _ => None,
        }
    }

    /// A duration option (`Message.durationOpt`).
    fn duration_option(&mut self, message: &Received<B>, code: u8) -> Option<Duration> {
        match self.word(message, code) {
            Some(w) => Some(duration_of(w)),
            None => None,
        }
    }

    /// Whether `code` is one of the message's configuration parameters:
    /// a configuration code with a valid value (`parametersOfWire`).
    fn parameter(&mut self, message: &Received<B>, code: u8) -> bool {
        parameter_in(&self.index, self.arenas.scratch.as_mut(), message, code)
    }

    /// The vendor class in effect (`m.vendorClass.orElse c.vendorClass`) is
    /// one the client recognizes.
    fn vendor_recognized(&mut self, message: &Received<B>) -> bool {
        let located = self.locate(message, 60);
        let values = self.arenas.values.as_ref();
        let vendors = self.arenas.vendors.as_ref();
        match located {
            dhcp::Located::At(at, n) => {
                listed(values, vendors, &message.payload.as_ref()[at..at + n])
            }
            dhcp::Located::Held(n) => listed(values, vendors, &self.arenas.scratch.as_ref()[..n]),
            _ => match self.config.vendor_class {
                Some(v) => listed(values, vendors, span_octets(values, v)),
                None => false,
            },
        }
    }

    /// `replyMatches` after its transaction test: the client identifier
    /// when the reply has one (RFC 6842 section 3), otherwise the hardware
    /// address.
    fn identified(&mut self, message: &Received<B>) -> bool {
        let located = self.locate(message, 61);
        let values = self.arenas.values.as_ref();
        match located {
            dhcp::Located::At(at, n) => {
                identifier_is(&self.config, values, &message.payload.as_ref()[at..at + n])
            }
            dhcp::Located::Held(n) => {
                identifier_is(&self.config, values, &self.arenas.scratch.as_ref()[..n])
            }
            _ => {
                let header = message.reading.header;
                if header.htype != self.config.htype {
                    return false;
                }
                let bytes = message.payload.as_ref();
                let hw = dhcp::chaddr(bytes);
                same(&hw[..header.hlen as usize], hardware(&self.config))
            }
        }
    }

    /// The server test of `acceptableOffer`: any server, or a listed one.
    fn server_acceptable(&self, server: u32) -> bool {
        match self.config.acceptable_servers {
            None => true,
            Some(servers) => contains(span_octets(self.arenas.values.as_ref(), servers), server),
        }
    }

    /// The lease test of `acceptableOffer`: an offered lease no shorter
    /// than the minimum.
    fn lease_acceptable(&self, lease: Option<Duration>) -> bool {
        match lease {
            Some(d) => dur_le(self.config.minimum_offer_lease, d),
            None => false,
        }
    }

    /// `acceptableOffer`.
    fn acceptable(&mut self, message: &Received<B>, server: u32, lease: Option<Duration>) -> bool {
        if !self.server_acceptable(server) {
            return false;
        }
        if !self.lease_acceptable(lease) {
            return false;
        }
        let required = self.config.required_offer_parameters;
        let count = span_octets(self.arenas.values.as_ref(), required).len();
        let mut all = true;
        let mut i = 0;
        while i < count {
            let code = span_octets(self.arenas.values.as_ref(), required)[i];
            if self.parameter(message, code) {
                i += 1;
            } else {
                all = false;
                i = count;
            }
        }
        all
    }

    /// The option values the client acts on.
    fn facts(&mut self, message: &Received<B>) -> Facts {
        Facts {
            server_id: self.word(message, 54),
            lease_time: self.duration_option(message, 51),
            renewal: self.duration_option(message, 58),
            rebinding: self.duration_option(message, 59),
            mask: self.received_mask(message),
        }
    }

    /// The message's subnet mask (option 1), when it is a configuration
    /// parameter (`subnetMask` of its parameters).
    fn received_mask(&mut self, message: &Received<B>) -> Option<u32> {
        if self.parameter(message, 1) {
            return self.word(message, 1);
        }
        None
    }

    /// `leaseFrom`: a coherent lease's server and timers, its origin
    /// being when the request was first sent.
    fn times(&self, yiaddr: u32, facts: Facts) -> Option<Times> {
        let duration = match facts.lease_time {
            Some(d) => lease_at_least(d, self.config.lease_seconds_min),
            None => return None,
        };
        let server = match facts.server_id {
            Some(s) => s,
            None => return None,
        };
        // RFC 2131 section 4.1: "DHCP clients MUST use the IP address
        // provided in the 'server identifier' option for any unicast
        // requests to the DHCP server", so it must be a host address.
        if !host_address(server) {
            return None;
        }
        if !usable(yiaddr, facts.mask) {
            return None;
        }
        let rel_end = deadline(0, duration);
        let (rel1, rel2) = lease_timers(
            relative_timer(duration, facts.renewal, 1, 2),
            relative_timer(duration, facts.rebinding, 7, 8),
            relative_timer(duration, None, 1, 2),
            relative_timer(duration, None, 7, 8),
            rel_end,
        );
        let origin = self.request_at;
        Some(Times {
            server,
            t1: after(origin, rel1),
            t2: after(origin, rel2),
            expires: after(origin, rel_end),
        })
    }

    /// `ackFor`, given the message is a DHCPACK: it gives the address the
    /// outstanding request named. The server identifier is not compared: a
    /// server "MAY use any of its network addresses in outgoing DHCP
    /// messages" (RFC 2131 section 4.1).
    fn ack_for(&self, yiaddr: u32) -> bool {
        match self.phase {
            Phase::Requesting => match &self.chosen {
                Some(o) => o.message.reading.header.yiaddr == yiaddr,
                None => false,
            },
            Phase::Rebooting => match &self.remembered {
                Some(l) => l.configuration.address == yiaddr,
                None => false,
            },
            Phase::Renewing => match &self.lease {
                Some(l) => l.configuration.address == yiaddr,
                None => false,
            },
            Phase::Rebinding => match &self.lease {
                Some(l) => l.configuration.address == yiaddr,
                None => false,
            },
            _ => false,
        }
    }

    /// `configured` for message `m` with address `address`.
    fn configure(&mut self, m: &Received<B>, address: u32) -> Configuration<B> {
        let vendor = self.vendor_recognized(m);
        let covered = covered_codes(
            self.arenas.defaults.as_ref(),
            self.host_rows,
            &self.index,
            self.arenas.scratch.as_mut(),
            m,
            vendor,
        );
        let mut broadcast = None;
        if !self.parameter(m, 28) {
            if !self.fallback_broadcast {
                broadcast = match self.mask(m) {
                    Some(mask) => Some(broadcast_address(address, mask)),
                    None => None,
                };
            }
        }
        Configuration {
            address,
            source: Some(m.clone()),
            vendor,
            covered,
            broadcast,
        }
    }

    /// The subnet mask in effect: the message's option 1, else the first
    /// fallback parameter with code 1 when it is an address.
    fn mask(&mut self, message: &Received<B>) -> Option<u32> {
        if self.parameter(message, 1) {
            return self.word(message, 1);
        }
        self.fallback_mask
    }

    /// `informDefaults`: every fallback parameter, and a broadcast address
    /// from the fallback mask when no fallback parameter gives one (RFC
    /// 2131 section 4.4.3, RFC 1122 section 3.3.6).
    fn defaults_configuration(&self, address: u32) -> Configuration<B> {
        let broadcast = if self.fallback_broadcast {
            None
        } else {
            match self.fallback_mask {
                Some(mask) => Some(broadcast_address(address, mask)),
                None => None,
            }
        };
        Configuration {
            address,
            source: None,
            vendor: false,
            covered: Codes::NONE,
            broadcast,
        }
    }

    /// `vendorNotices`.
    fn vendor_notices(&mut self, message: &Received<B>) {
        match self.config.vendor_class {
            None => {}
            Some(_) => {
                let ok = if self.parameter(message, 43) {
                    self.vendor_recognized(message)
                } else {
                    false
                };
                if !ok {
                    self.notice(Notice::VendorUnavailable);
                }
            }
        }
    }

    /// `fuzzLease`: move default T1 and T2 by the same random amount, less
    /// than a quarter of their smallest gap.
    fn fuzz<E: Entropy>(&self, entropy: &E, facts: Facts, times: Times) -> Times {
        let (t1, t2, ends) = match (times.t1, times.t2, times.expires) {
            (Some(a), Some(b), Some(c)) => (a, b, c),
            _ => return times,
        };
        let first = if t2 >= t1 { t2 - t1 } else { 0 };
        let second = if ends >= t2 { ends - t2 } else { 0 };
        let smaller = if first <= second { first } else { second };
        let radius = smaller / 4;
        let fuzz = if radius == 0 {
            0
        } else {
            draw(entropy, self.entropy_index, radius - 1)
        };
        let new_t1 = match facts.renewal {
            None => t1 + fuzz,
            Some(_) => t1,
        };
        let new_t2 = match facts.rebinding {
            None => t2 + fuzz,
            Some(_) => t2,
        };
        Times {
            server: times.server,
            t1: Some(new_t1),
            t2: Some(new_t2),
            expires: times.expires,
        }
    }

    /// `acceptAck`.
    fn accept_ack<E: Entropy>(
        &mut self,
        entropy: &E,
        message: Received<B>,
        facts: Facts,
        times: Times,
    ) {
        // dhcpcd `dhcp_handledhcp`: "No NAK, so reset the backoff".
        self.nak_backoff_ms = 0;
        if reached(self.now, times.expires) {
            let old = match &self.lease {
                Some(l) => Some(l.configuration.address),
                None => None,
            };
            match old {
                Some(address) => self.expire(entropy, address),
                None => self.restart(entropy, 0),
            }
            return;
        }
        let fuzzed = self.fuzz(entropy, facts, times);
        let address = message.reading.header.yiaddr;
        let configuration = self.configure(&message, address);
        let lease = Lease {
            configuration,
            server: fuzzed.server,
            origin: self.request_at,
            t1: fuzzed.t1,
            t2: fuzzed.t2,
            expires: fuzzed.expires,
        };
        self.entropy_index += 1;
        self.vendor_notices(&message);
        if self.awaits_check() {
            self.hold_candidate(lease);
        } else {
            self.bind_ack(lease);
        }
    }

    /// Whether an accepted lease waits for its address check: the initial
    /// ACK in REQUESTING or REBOOTING (RFC 2131 sections 3.1 and 4.4.1).
    fn awaits_check(&self) -> bool {
        matches!(self.phase, Phase::Requesting | Phase::Rebooting)
    }

    /// A renewing or rebinding ACK applies the lease at once (RFC 2131
    /// section 4.4.5).
    fn bind_ack(&mut self, lease: Lease<B>) {
        let configuration = lease.configuration.clone();
        self.phase = Phase::Bound;
        self.lease = Some(lease);
        self.candidate = None;
        self.next_at = None;
        self.notice(Notice::Initialized(configuration));
    }

    /// The candidate lease waits for its address check.
    fn hold_candidate(&mut self, lease: Lease<B>) {
        let address = lease.configuration.address;
        self.candidate = Some(lease);
        self.next_at = None;
        self.push(Output::CheckAddress(address));
    }

    /// `informAck`.
    fn inform_ack(&mut self, message: Received<B>) {
        self.nak_backoff_ms = 0;
        self.phase = Phase::Informed;
        self.next_at = None;
        self.vendor_notices(&message);
        let address = match self.inform_address {
            Some(a) => a,
            None => 0,
        };
        let configuration = self.configure(&message, address);
        self.notice(Notice::Initialized(configuration));
    }

    /// Whether the client is verifying a remembered lease (REBOOTING).
    fn rebooting(&self) -> bool {
        matches!(self.phase, Phase::Rebooting)
    }

    /// `nakClient`.
    fn nak<E: Entropy>(&mut self, entropy: &E) {
        self.reboot_rejected |= self.rebooting();
        let address = match &self.lease {
            Some(l) => Some(l.configuration.address),
            None => None,
        };
        match address {
            Some(a) => {
                self.previous_address = Some(a);
                self.notice(Notice::StopAddress(a));
            }
            None => {}
        }
        // dhcpcd `dhcp_handledhcp`: "If we constantly get NAKS then we
        // should slowly back off".
        let wait = self.nak_backoff_ms;
        self.restart(entropy, wait);
        self.nak_backoff_ms = nak_backoff_next(wait, self.config.nak_backoff_milliseconds_max);
    }

    /// `collectOffer`.
    fn collect(&mut self, message: Received<B>, server: u32) {
        let row = self.offer_count;
        if row < OFFERS {
            self.offers[row] = Some(Offer { message, server });
            self.offer_count = row + 1;
        }
        match self.choose_at {
            Some(_) => {}
            None => self.choose_at = Some(self.now + self.config.collect_milliseconds),
        }
    }

    /// `ClientInputStep`, in a state with room.
    fn input<E: Entropy>(&mut self, entropy: &E, message: Received<B>) {
        // `replyMatches` begins with the transaction; only a message of
        // this transaction is indexed and read.
        if message.reading.header.xid != self.xid {
            return;
        }
        self.index
            .build(message.payload.as_ref(), message.reading.overload);
        if !self.identified(&message) {
            return;
        }
        let kind = message.reading.kind;
        match self.phase {
            Phase::Selecting => {
                match kind {
                    dhcp::MessageType::Offer => {}
                    _ => return,
                }
                if !host_address(message.reading.header.yiaddr) {
                    return;
                }
                let server = match self.word(&message, 54) {
                    Some(s) => s,
                    None => return,
                };
                let lease = self.duration_option(&message, 51);
                // An offer the preferences refuse takes no row, so it keeps
                // no acceptable one out (as in dhclient's `dhcpoffer`).
                if self.acceptable(&message, server, lease) {
                    self.collect(message, server);
                }
            }
            Phase::Informing => match kind {
                dhcp::MessageType::Ack => self.inform_ack(message),
                _ => {}
            },
            Phase::Requesting => self.answer(entropy, message),
            Phase::Rebooting => self.answer(entropy, message),
            Phase::Renewing => self.answer(entropy, message),
            Phase::Rebinding => self.answer(entropy, message),
            _ => {}
        }
    }

    /// A DHCPNAK or DHCPACK for an outstanding request.
    fn answer<E: Entropy>(&mut self, entropy: &E, message: Received<B>) {
        match message.reading.kind {
            dhcp::MessageType::Nak => self.nak(entropy),
            dhcp::MessageType::Ack => {
                let waiting = match &self.candidate {
                    Some(_) => true,
                    None => false,
                };
                if waiting {
                    return;
                }
                let facts = self.facts(&message);
                let yiaddr = message.reading.header.yiaddr;
                if !self.ack_for(yiaddr) {
                    return;
                }
                match self.times(yiaddr, facts) {
                    Some(times) => self.accept_ack(entropy, message, facts, times),
                    None => {}
                }
            }
            _ => {}
        }
    }

    /// `bindClient`.
    fn bind(&mut self) {
        let lease = self.candidate.take();
        let lease = match lease {
            Some(l) => l,
            None => return,
        };
        let address = lease.configuration.address;
        let configuration = lease.configuration.clone();
        self.phase = Phase::Bound;
        self.lease = Some(lease);
        self.remembered = None;
        self.next_at = None;
        self.chosen = None;
        self.clear_offers();
        self.choose_at = None;
        self.notice(Notice::Initialized(configuration));
        self.push(Output::AnnounceAddress(address));
        match self.previous_address.take() {
            Some(old) => {
                if old != address {
                    self.notice(Notice::AddressChanged(old, address));
                }
            }
            None => {}
        }
    }

    /// `declineClient`.
    fn decline<E: Entropy>(&mut self, entropy: &E) {
        let (address, server) = match &self.candidate {
            Some(l) => (l.configuration.address, l.server),
            None => (0, 0),
        };
        let xid = self.select_xid(entropy);
        self.emit_selected(Kind::Decline(address, server), xid);
        self.restart(entropy, 10000);
    }

    /// `bootClient`. A saved lease is rebooted only when its times are in
    /// order (RFC 2131 section 4.4.5: "T1 MUST be earlier than T2, which,
    /// in turn, MUST be earlier than the time at which the client's lease
    /// will expire"), its server is a host address (section 4.1: the client
    /// "MUST use the IP address provided in the 'server identifier' option
    /// for any unicast requests"), and no DHCPNAK has refused a remembered
    /// address.
    fn boot<E: Entropy>(&mut self, entropy: &E, saved: Option<Lease<B>>) {
        self.last_xid = None;
        self.nak_backoff_ms = 0;
        self.restart(entropy, 0);
        match saved {
            Some(l) => {
                if times_ok(l.t1, l.t2, l.expires) & host_address(l.server) & !self.reboot_rejected
                {
                    self.phase = Phase::InitReboot;
                    self.remembered = Some(l);
                    self.next_at = Some(self.now);
                }
            }
            None => {}
        }
    }

    /// `startInform`.
    fn start_inform<E: Entropy>(&mut self, entropy: &E, address: u32) {
        self.phase = Phase::Informing;
        self.inform_address = Some(address);
        self.started_at = self.now;
        self.known_tried = false;
        self.last_xid = None;
        self.new_transaction(entropy);
        self.emit(Kind::Inform(address));
        self.schedule_retry(entropy);
    }

    /// `releaseClient`. The DHCPRELEASE carries an 'xid' the client selects
    /// (RFC 2131 Table 5).
    fn release<E: Entropy>(&mut self, entropy: &E) {
        let lease = self.lease.take();
        let lease = match lease {
            Some(l) => l,
            None => return,
        };
        let address = lease.configuration.address;
        let xid = self.select_xid(entropy);
        self.emit_selected(Kind::Release(address, lease.server), xid);
        self.release_ahead = self.outputs.len();
        self.phase = Phase::Stopped;
        self.remembered = None;
        self.candidate = None;
        self.next_at = None;
        self.releasing = Some(lease);
        self.notice(Notice::StopAddress(address));
    }

    /// One input (`ClientTransition`): the call the action names.
    pub fn step<E: Entropy>(&mut self, entropy: &E, action: Action<B>) -> Observation<B> {
        match action {
            Action::Tick(elapsed) => {
                if self.tick(entropy, elapsed) {
                    Observation::Consumed
                } else {
                    Observation::Refused
                }
            }
            Action::Receive(message) => self.receive_step(entropy, message),
            Action::Probe(address, result) => match self.probe(entropy, address, result) {
                Answer::Consumed => Observation::Consumed,
                Answer::Busy => Observation::Blocked(None),
                Answer::Refused => Observation::Refused,
            },
            Action::Command(command) => match self.command(entropy, command) {
                Answer::Consumed => Observation::Consumed,
                Answer::Busy => Observation::Busy,
                Answer::Refused => Observation::Refused,
            },
            Action::Drain => self.drain_step(entropy),
        }
    }

    /// [`Action::Drain`]: past [`LIMIT`] the drain is `Refused`, not an
    /// empty `Output`, so an observation of no output means an empty
    /// queue.
    fn drain_step<E: Entropy>(&mut self, entropy: &E) -> Observation<B> {
        if !self.within() {
            return Observation::Refused;
        }
        Observation::Output(self.drain(entropy))
    }

    /// [`Action::Receive`]: past [`LIMIT`] the receive is `Refused` (the
    /// message is dropped), not `Blocked`, so a blocked observation means
    /// no room for the message.
    fn receive_step<E: Entropy>(&mut self, entropy: &E, message: Received<B>) -> Observation<B> {
        if !self.within() {
            return Observation::Refused;
        }
        match self.receive(entropy, message) {
            None => Observation::Consumed,
            Some(back) => Observation::Blocked(Some(back)),
        }
    }

    // Every call ends by running the timers that are due until none is or
    // the next waits for room, so between calls no timer step is enabled
    // (`ClientPump` from the state is the state itself). A call therefore
    // starts with the spec's leading `ClientPump` already done.

    /// `ClientAdvance` then `ClientPump`: `elapsed` milliseconds pass.
    /// Refused (`false`) only when the clock would pass [`LIMIT`].
    pub fn tick<E: Entropy>(&mut self, entropy: &E, elapsed: u64) -> bool {
        if !self.within() {
            return false;
        }
        if elapsed > LIMIT - self.now {
            return false;
        }
        self.now += elapsed;
        self.pump(entropy);
        true
    }

    /// A received server message (`ClientOperation.receive`). `None` when
    /// it was taken; the message back when there is no room for it
    /// (`fullReceive`), or past [`LIMIT`].
    pub fn receive<E: Entropy>(
        &mut self,
        entropy: &E,
        message: Received<B>,
    ) -> Option<Received<B>> {
        if !self.within() {
            return Some(message);
        }
        if !self.room() {
            return Some(message);
        }
        self.input(entropy, message);
        self.pump(entropy);
        None
    }

    /// The result of the address check of `address`
    /// (`ClientOperation.clear`, `conflict`, `staleProbe`). Busy when there
    /// is no room for its output (`fullProbe`); refused past [`LIMIT`].
    pub fn probe<E: Entropy>(&mut self, entropy: &E, address: u32, result: ProbeResult) -> Answer {
        if !self.within() {
            return Answer::Refused;
        }
        let checking = match &self.candidate {
            Some(l) => l.configuration.address == address,
            None => false,
        };
        if !checking {
            return Answer::Consumed;
        }
        if !self.output_room() {
            return Answer::Busy;
        }
        match result {
            ProbeResult::Clear => self.bind(),
            ProbeResult::InUse => self.decline(entropy),
        }
        self.pump(entropy);
        Answer::Consumed
    }

    /// An upper-layer command. Busy when there is no room for its output;
    /// refused when the spec has no transition for it, or past [`LIMIT`].
    pub fn command<E: Entropy>(&mut self, entropy: &E, command: Command<B>) -> Answer {
        if !self.within() {
            return Answer::Refused;
        }
        if !self.output_room() {
            return Answer::Busy;
        }
        let answer = self.apply(entropy, command);
        match answer {
            Answer::Consumed => self.pump(entropy),
            Answer::Busy => {}
            Answer::Refused => {}
        }
        answer
    }

    /// BOUND with a lease: the state `ClientOperation.early` renews from
    /// (RFC 2131 section 4.4.5).
    fn renewable(&self) -> bool {
        match self.phase {
            Phase::Bound => match &self.lease {
                Some(_) => true,
                None => false,
            },
            _ => false,
        }
    }

    fn apply<E: Entropy>(&mut self, entropy: &E, command: Command<B>) -> Answer {
        match command {
            Command::Boot(saved) => match self.phase {
                Phase::Stopped => {
                    self.boot(entropy, saved);
                    Answer::Consumed
                }
                _ => Answer::Refused,
            },
            Command::NetworkChanged => {
                let saved = self.lease.take();
                match &saved {
                    Some(l) => {
                        let address = l.configuration.address;
                        self.notice(Notice::StopAddress(address));
                    }
                    None => {}
                }
                self.boot(entropy, saved);
                Answer::Consumed
            }
            Command::Inform(address) => match self.phase {
                Phase::Stopped => {
                    if !host_address(address) {
                        return Answer::Refused;
                    }
                    self.start_inform(entropy, address);
                    Answer::Consumed
                }
                _ => Answer::Refused,
            },
            Command::RenewEarly => {
                if !self.renewable() {
                    return Answer::Refused;
                }
                self.begin_renewal(entropy, false);
                Answer::Consumed
            }
            Command::Release => match &self.lease {
                Some(_) => {
                    self.release(entropy);
                    Answer::Consumed
                }
                None => Answer::Refused,
            },
        }
    }

    /// The oldest output, then the timers its room lets run
    /// (`ClientOperation.drain` then `ClientPump`). `None` when the queue is
    /// empty, or past [`LIMIT`], where nothing changes: taking an output
    /// there could enable a timer the pump may not run.
    pub fn drain<E: Entropy>(&mut self, entropy: &E) -> Option<Output<B>> {
        if !self.within() {
            return None;
        }
        let output = self.outputs.pop();
        match &output {
            Some(_) => {
                if self.release_ahead > 0 {
                    self.release_ahead -= 1;
                }
                self.pump(entropy);
            }
            None => {}
        }
        output
    }
}

/// Whether `code` is one of `message`'s configuration parameters: a
/// configuration code with a valid value (`parametersOfWire`). `index` is
/// the message's; a split value is joined into `scratch`.
fn parameter_in<B: AsRef<[u8]>>(
    index: &dhcp::Index,
    scratch: &mut [u8],
    message: &Received<B>,
    code: u8,
) -> bool {
    if !configuration_code(code) {
        return false;
    }
    if !index.has(code) {
        return false;
    }
    let bytes = message.payload.as_ref();
    match dhcp::locate(bytes, message.reading.overload, index, code, scratch) {
        dhcp::Located::At(at, n) => values::valid(code, &bytes[at..at + n]),
        dhcp::Located::Held(n) => values::valid(code, &scratch[..n]),
        _ => false,
    }
}

/// The fallback parameters `message` covers: those it carries as
/// configuration parameters, vendor information (43) only when the
/// vendor is recognized.
fn covered_codes<B: AsRef<[u8]>>(
    explicit: &[Parameter],
    host: Codes,
    index: &dhcp::Index,
    scratch: &mut [u8],
    message: &Received<B>,
    vendor: bool,
) -> Codes {
    let mut covered = Codes::NONE;
    let mut i = 0;
    while i < explicit.len() {
        cover(
            &mut covered,
            index,
            scratch,
            message,
            vendor,
            explicit[i].code,
        );
        i += 1;
    }
    let mut j = 0;
    while j < CATALOG.len() {
        let code = CATALOG[j];
        if host.has(code) {
            cover(&mut covered, index, scratch, message, vendor, code);
        }
        j += 1;
    }
    covered
}

/// Adds `code` to `covered` when `message` carries it as a configuration
/// parameter, vendor information (43) only when the vendor is recognized.
fn cover<B: AsRef<[u8]>>(
    covered: &mut Codes,
    index: &dhcp::Index,
    scratch: &mut [u8],
    message: &Received<B>,
    vendor: bool,
    code: u8,
) {
    // An absent code is one table read (`Index::has`).
    if index.has(code) & ((code != 43) | vendor) {
        if parameter_in(index, scratch, message, code) {
            covered.add(code);
        }
    }
}

/// Whether a host may take `a` as its own address (`hostAddress`), RFC
/// 1122 section 3.2.1.3. "(b) { 0, <Host-number> } Specified host on this
/// network. It MUST NOT be sent, except as a source address as part of an
/// initialization procedure by which the host learns its full IP
/// address." "(c) { -1, -1 } Limited broadcast. It MUST NOT be used as a
/// source address." "(g) { 127, <any> } Internal host loopback address.
/// Addresses of this form MUST NOT appear outside a host." "Class D
/// addresses are used for IP multicasting [IP:4], while Class E addresses
/// are reserved for experimental use." So 0/8, 127/8 and 224/3 (which
/// holds 255.255.255.255) are refused.
pub(crate) fn host_address(a: u32) -> bool {
    let first = a >> 24;
    (first != 0) & (first != 127) & ((a >> 28) < 14)
}

/// Whether the host part of `a` under `mask` is one no host may have
/// (`reservedHost`), RFC 1122 section 3.2.1.3: "(d) { <Network-number>, -1 }
/// Directed broadcast to the specified network. It MUST NOT be used as a
/// source address", "(e) { <Network-number>, <Subnet-number>, -1 }
/// Directed broadcast to the specified subnet. It MUST NOT be used as a
/// source address", and "IP addresses are not
/// permitted to have the value 0 or -1 for any of the <Host-number>,
/// <Network-number>, or <Subnet-number> fields (except in the special
/// cases listed above). This implies that each of these fields will be at
/// least two bits long." A host part of fewer than two bits (a /31 by RFC
/// 3021 section 2.1, or a /32) has no such values.
fn reserved_host(a: u32, mask: u32) -> bool {
    let host = !mask;
    if host == 0 {
        return false;
    }
    let part = a & host;
    ((host & (host - 1)) != 0) & ((part == host) | (part == 0))
}

/// Whether the network number of `a` under `mask` is 0 or -1
/// (`reservedNetwork`), the same sentence of RFC 1122 section 3.2.1.3 on
/// the <Network-number> field. The mask names the network number: "which
/// bits in a 32-bit IPv4 address are interpreted as the network number (or
/// prefix)" (RFC 4632 section 3).
fn reserved_network(a: u32, mask: u32) -> bool {
    let network = a & mask;
    (network == 0) | (network == mask)
}

/// The mask of the address's class (`unsubnettedMask`): a host given no
/// address mask will "use an unsubnetted mask" (RFC 1122 section 3.2.2.9).
/// Class D and E addresses have none; they are not host addresses.
#[must_use]
pub fn unsubnetted_mask(a: u32) -> u32 {
    if a < 0x8000_0000 {
        0xFF00_0000
    } else if a < 0xC000_0000 {
        0xFFFF_0000
    } else if a < 0xE000_0000 {
        0xFFFF_FF00
    } else {
        0xFFFF_FFFF
    }
}

/// Whether a server may lease `a` to the client (`usableAddress`): a host
/// address whose host number and network number, under the message's own
/// subnet mask or else its unsubnetted mask, are neither all zeros nor all
/// ones.
fn usable(a: u32, mask: Option<u32>) -> bool {
    if !host_address(a) {
        return false;
    }
    let m = match mask {
        Some(m) => m,
        None => unsubnetted_mask(a),
    };
    if reserved_host(a, m) {
        return false;
    }
    !reserved_network(a, m)
}

/// A moment on the client's clock as a wake, `None` being never.
const fn moment(at: Option<u64>) -> Option<Time> {
    match at {
        Some(t) => Some(Time(t)),
        None => None,
    }
}

/// Encodes a 32-bit unsigned integer into 4 big-endian octets.
const fn u32_bytes(v: u32) -> [u8; 4] {
    [(v >> 24) as u8, (v >> 16) as u8, (v >> 8) as u8, v as u8]
}

/// Encodes a 16-bit unsigned integer into 2 big-endian octets.
const fn u16_bytes(v: u16) -> [u8; 2] {
    [(v >> 8) as u8, v as u8]
}

/// Appends option `code` holding `value` ([`dhcp::Writer::option`]):
/// false when it does not fit.
fn put(w: &mut dhcp::Writer, code: u8, value: &[u8], out: &mut [u8]) -> bool {
    match w.option(code, value, out) {
        Ok(()) => true,
        Err(_) => false,
    }
}

/// Writes the filtered parameter request list (without codes 51, 58, 59) to
/// `w`, in instances of 255 codes and a last shorter one.
fn write_filtered_prl(w: &mut dhcp::Writer, prl: &[u8], out: &mut [u8]) -> bool {
    let mut chunk = [0u8; 255];
    let mut n = 0usize;
    let mut i = 0usize;
    while i < prl.len() {
        let c = prl[i];
        if (c != 51) & (c != 58) & (c != 59) {
            chunk[n] = c;
            n += 1;
            if n == 255 {
                if !put(w, 55, &chunk, out) {
                    return false;
                }
                n = 0;
            }
        }
        i += 1;
    }
    if n > 0 {
        put(w, 55, &chunk[..n], out)
    } else {
        true
    }
}

/// Writes the client identifier option (61) the configuration sends.
fn write_client_id(
    cfg: &ClientConfig,
    values: &[u8],
    w: &mut dhcp::Writer,
    out: &mut [u8],
) -> bool {
    match cfg.client_id {
        ClientId::Absent => true,
        ClientId::Octets(id) => put(w, 61, span_octets(values, id), out),
        ClientId::Hardware => {
            let hw = hardware(cfg);
            let mut id = [0u8; 17];
            id[0] = cfg.htype;
            id[1..1 + hw.len()].copy_from_slice(hw);
            put(w, 61, &id[..1 + hw.len()], out)
        }
    }
}

/// Writes an address option (50 or 54) when there is an address.
fn write_address(w: &mut dhcp::Writer, code: u8, address: Option<u32>, out: &mut [u8]) -> bool {
    match address {
        Some(a) => put(w, code, &u32_bytes(a), out),
        None => true,
    }
}

/// Writes the lease time option (51) when there is a lease time.
fn write_lease(w: &mut dhcp::Writer, lease: Option<Duration>, out: &mut [u8]) -> bool {
    match lease {
        Some(d) => {
            let word = match d {
                Duration::Seconds(s) => s,
                Duration::Infinity => u32::MAX,
            };
            put(w, 51, &u32_bytes(word), out)
        }
        None => true,
    }
}

/// Writes the parameter request list (55) a send carries.
fn write_request_list(
    send: &Send,
    cfg: &ClientConfig,
    values: &[u8],
    w: &mut dhcp::Writer,
    out: &mut [u8],
) -> bool {
    match cfg.prl {
        Some(span) => match send.prl {
            Prl::Omitted => true,
            Prl::Configured => put(w, 55, span_octets(values, span), out),
            Prl::Filtered => write_filtered_prl(w, span_octets(values, span), out),
        },
        None => true,
    }
}

/// Writes the maximum message size (57) and the vendor class (60) when the
/// send carries them.
fn write_extras(
    send: &Send,
    cfg: &ClientConfig,
    values: &[u8],
    w: &mut dhcp::Writer,
    out: &mut [u8],
) -> bool {
    if !send.extras {
        return true;
    }
    if !put(w, 57, &u16_bytes(cfg.maximum_size), out) {
        return false;
    }
    match cfg.vendor_class {
        Some(v) => put(w, 60, span_octets(values, v), out),
        None => true,
    }
}

/// Writes the message option (56) a send carries.
fn write_diagnostic(send: &Send, w: &mut dhcp::Writer, out: &mut [u8]) -> bool {
    match send.diagnostic {
        Diagnostic::None => true,
        Diagnostic::InUse => put(w, 56, b"Address in use", out),
        Diagnostic::Released => put(w, 56, b"Released", out),
    }
}

/// Writes the trailing options of a client `Send` (PRL, extras, diagnostic).
fn write_send_tail(
    send: &Send,
    cfg: &ClientConfig,
    values: &[u8],
    w: &mut dhcp::Writer,
    out: &mut [u8],
) -> bool {
    if !write_request_list(send, cfg, values, w, out) {
        return false;
    }
    if !write_extras(send, cfg, values, w, out) {
        return false;
    }
    write_diagnostic(send, w, out)
}

/// The DHCP message type option's value for a send (RFC 2132 section 9.6).
const fn message_type(kind: SendType) -> u8 {
    match kind {
        SendType::Discover => 1,
        SendType::Request => 3,
        SendType::Decline => 4,
        SendType::Release => 7,
        SendType::Inform => 8,
    }
}

impl Send {
    /// The fixed fields of this send (RFC 2131 section 2).
    fn fixed(&self, cfg: &ClientConfig) -> dhcp::Fixed {
        let hw = hardware(cfg);
        let hlen = hw.len();
        let mut chaddr = [0u8; 16];
        chaddr[..hlen].copy_from_slice(hw);
        dhcp::Fixed {
            header: dhcp::Header {
                op: 1,
                htype: cfg.htype,
                hlen: hlen as u8,
                hops: 0,
                xid: self.xid,
                secs: self.secs,
                flags: if self.broadcast { 0x8000 } else { 0 },
                ciaddr: self.ciaddr,
                yiaddr: 0,
                siaddr: 0,
                giaddr: 0,
            },
            chaddr,
            overload: dhcp::Overload::None,
        }
    }

    /// Starts encoding this client send into `out` via `crates/protocols/dhcp`'s
    /// [`dhcp::Writer`], writing the fixed header, magic cookie, and all
    /// standard RFC 2131 Table 5 options, from the configuration `cfg` and
    /// its values arena `values` ([`Client::values`]). Callers may append
    /// extra options before calling [`dhcp::Writer::finish`].
    pub fn start_encode(
        &self,
        cfg: &ClientConfig,
        values: &[u8],
        out: &mut [u8],
    ) -> Option<dhcp::Writer> {
        let fixed = self.fixed(cfg);
        let mut w = match dhcp::Writer::start(&fixed, &[], &[], out) {
            Ok(w) => w,
            Err(_) => return None,
        };
        if !put(&mut w, 53, &[message_type(self.kind)], out) {
            return None;
        }
        if !write_client_id(cfg, values, &mut w, out) {
            return None;
        }
        if !write_address(&mut w, 50, self.requested_ip, out) {
            return None;
        }
        if !write_address(&mut w, 54, self.server_id, out) {
            return None;
        }
        if !write_lease(&mut w, self.lease_time, out) {
            return None;
        }
        if !write_send_tail(self, cfg, values, &mut w, out) {
            return None;
        }
        Some(w)
    }

    /// Encodes this client send into `out`, padded to the 300-octet BOOTP
    /// minimum with zero pad octets after 'end' (RFC 2131 §2, RFC 2132 §3.2).
    pub fn encode(&self, cfg: &ClientConfig, values: &[u8], out: &mut [u8]) -> Option<usize> {
        let w = match self.start_encode(cfg, values, out) {
            Some(w) => w,
            None => return None,
        };
        match w.finish(300, out) {
            Ok(len) => Some(len),
            Err(_) => None,
        }
    }
}
