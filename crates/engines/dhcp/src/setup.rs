//! What a program sets on a [`Builder`](crate::Builder), and its copy in the
//! memory of the client.

use core::net::Ipv4Addr;
use core::time;
use fictionet_core::Time;

use crate::server::Span;
use crate::{
    ClientConfig, ClientId, Duration, Hardware, HostContext, Identifier, LIMIT, LeaseTime,
    Parameter, Value,
};

/// A span of time, as [`time::Duration`] counts it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct TimeSpan {
    pub seconds: u64,
    pub nanoseconds: u32,
}

impl TimeSpan {
    pub const fn of(span: time::Duration) -> Self {
        Self {
            seconds: span.as_secs(),
            nanoseconds: span.subsec_nanos(),
        }
    }

    /// In milliseconds, a part of one as a whole one. `None` past [`LIMIT`].
    pub const fn milliseconds(self) -> Option<u64> {
        if self.seconds > LIMIT / 1000 {
            return None;
        }
        let part = (self.nanoseconds as u64 + 999_999) / 1_000_000;
        let all = self.seconds * 1000 + part;
        if all > LIMIT { None } else { Some(all) }
    }

    /// In seconds, a part of one as a whole one. `None` when they do not fit.
    pub const fn whole_seconds(self) -> Option<u32> {
        if self.seconds > u32::MAX as u64 {
            return None;
        }
        let all = if self.nanoseconds == 0 {
            self.seconds
        } else {
            self.seconds + 1
        };
        if all > u32::MAX as u64 {
            None
        } else {
            Some(all as u32)
        }
    }

    /// As a message carries a lease of this span, or the seconds of one that
    /// ends too late: 0xffffffff means no end (RFC 2132 section 9.2).
    pub const fn carried(self) -> Result<Duration, u64> {
        let part = (self.nanoseconds > 0) as u64;
        let seconds = self.seconds.saturating_add(part);
        if seconds < u32::MAX as u64 {
            Ok(Duration::Seconds(seconds as u32))
        } else {
            Err(seconds)
        }
    }
}

impl LeaseTime {
    /// The span of a lease that ends.
    pub(crate) const fn span(self) -> Option<TimeSpan> {
        match self {
            Self::Ends(time) => Some(TimeSpan::of(time)),
            Self::NoEnd => None,
        }
    }

    pub(crate) const fn carried(self) -> Result<Duration, u64> {
        match self.span() {
            Some(span) => span.carried(),
            None => Ok(Duration::Infinity),
        }
    }
}

/// The settings, by the names of the builder's methods.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Settings<'a> {
    pub hardware: Hardware<'a>,
    pub client_id: ClientId<'a>,
    pub request_list: Option<&'a [u8]>,
    pub vendor_class: Option<&'a [u8]>,
    pub recognized_vendors: &'a [&'a [u8]],
    pub requested_address: Option<Ipv4Addr>,
    pub requested_lease: Option<LeaseTime>,
    pub known_server: Option<Ipv4Addr>,
    pub message_bytes: u16,
    pub hears_unicast_unconfigured: bool,
    pub host: HostContext,
    pub defaults: &'a [Parameter<'a>],
    pub accept_servers: Option<&'a [Ipv4Addr]>,
    pub require_options: &'a [u8],
    pub lease_least: LeaseTime,
    pub collect_offers: TimeSpan,
    pub request_attempts: u64,
    pub reboot_fallback: bool,
    pub sequential_identifiers: bool,
    pub new_identifier_on_retry: bool,
    pub bound_lease_least: TimeSpan,
    pub nak_backoff_most: TimeSpan,
}

/// The spans of time, in the client's units.
pub(crate) struct Waits {
    pub requested_lease: Option<Duration>,
    pub lease_least: Duration,
    pub collect_ms: u64,
    pub nak_backoff_ms: u64,
    pub lease_s: u32,
}

impl Hardware<'_> {
    pub(crate) const fn length(self) -> usize {
        match self {
            Hardware::Ethernet(address) => address.len(),
            Hardware::Other { address, .. } => address.len(),
        }
    }
}

impl Settings<'_> {
    /// The octets [`store`](Self::store) writes. A count that does not fit
    /// ends at the largest one, which no memory has.
    pub const fn octets(&self) -> usize {
        let (id, servers) = (self.client_id, self.accept_servers);
        let id = match id {
            ClientId::Octets(id) => id.len(),
            ClientId::Hardware | ClientId::Absent => 0,
        };
        let servers = match servers {
            Some(servers) => {
                let two = servers.len().saturating_add(servers.len());
                two.saturating_add(two)
            }
            None => 0,
        };
        let vendors = self.recognized_vendors;
        let mut all = id.saturating_add(length(self.request_list));
        all = all.saturating_add(length(self.vendor_class));
        all = all.saturating_add(servers);
        all = all.saturating_add(self.require_options.len());
        all = all.saturating_add(self.defaults.len());
        all.saturating_add(total(vendors, 0, vendors.len()))
    }

    /// Writes every list to `values`, one after the other, and where each of
    /// `recognized_vendors` is to `vendors`. They are as long as the
    /// builder's layout says.
    pub fn store(
        &self,
        opened: Time,
        waits: &Waits,
        values: &mut [u8],
        vendors: &mut [Span],
    ) -> ClientConfig {
        let (htype, hlen, chaddr) = address(self.hardware);
        let (client_id, at) = identifier(self.client_id, values);
        let (prl, at) = write_maybe(self.request_list, values, at);
        let (vendor_class, at) = write_maybe(self.vendor_class, values, at);
        let (acceptable_servers, at) = write_addresses(self.accept_servers, values, at);
        let (required_offer_parameters, at) = write(self.require_options, values, at);
        let (defaults, at) = write_codes(self.defaults, values, at);
        write_each(self.recognized_vendors, vendors, values, at);
        ClientConfig {
            opened_ms: opened.as_millis(),
            htype,
            hlen,
            chaddr,
            client_id,
            prl,
            vendor_class,
            requested_ip: self.requested_address,
            requested_lease: waits.requested_lease,
            known_server: self.known_server,
            maximum_size: self.message_bytes,
            can_receive_unconfigured_unicast: self.hears_unicast_unconfigured,
            host: self.host,
            acceptable_servers,
            required_offer_parameters,
            defaults,
            minimum_offer_lease: waits.lease_least,
            collect_milliseconds: waits.collect_ms,
            request_attempts: self.request_attempts,
            reboot_fallback: self.reboot_fallback,
            sequential_identifiers: self.sequential_identifiers,
            new_identifier_on_retry: self.new_identifier_on_retry,
            lease_seconds_min: waits.lease_s,
            nak_backoff_milliseconds_max: waits.nak_backoff_ms,
        }
    }
}

const fn length(list: Option<&[u8]>) -> usize {
    match list {
        Some(list) => list.len(),
        None => 0,
    }
}

/// The octets of the lists from `from` to before `to`. It halves the range:
/// Aeneas has no form for a loop over a list of lists.
const fn total(lists: &[&[u8]], from: usize, to: usize) -> usize {
    if from >= to {
        return 0;
    }
    if to - from == 1 {
        return lists[from].len();
    }
    let middle = from + (to - from) / 2;
    total(lists, from, middle).saturating_add(total(lists, middle, to))
}

/// 'htype', 'hlen' and 'chaddr' (RFC 2131 section 2) of an address of at most
/// 16 octets.
fn address(hardware: Hardware<'_>) -> (u8, u8, [u8; 16]) {
    let mut chaddr = [0; 16];
    match hardware {
        Hardware::Ethernet(address) => {
            chaddr[..6].copy_from_slice(&address);
            (1, 6, chaddr)
        }
        Hardware::Other { kind, address } => {
            chaddr[..address.len()].copy_from_slice(address);
            (kind, address.len() as u8, chaddr)
        }
    }
}

/// Writes `x` to `values` from `at`: where it is, and where the next goes.
pub(crate) fn write(x: &[u8], values: &mut [u8], at: usize) -> (Span, usize) {
    let mut i = 0;
    while i < x.len() {
        values[at + i] = x[i];
        i += 1;
    }
    let length = x.len();
    (Span { start: at, length }, at + length)
}

fn write_maybe(x: Option<&[u8]>, values: &mut [u8], at: usize) -> (Option<Span>, usize) {
    match x {
        Some(x) => {
            let (span, next) = write(x, values, at);
            (Some(span), next)
        }
        None => (None, at),
    }
}

fn identifier(id: ClientId<'_>, values: &mut [u8]) -> (Identifier, usize) {
    match id {
        ClientId::Absent => (Identifier::Absent, 0),
        ClientId::Hardware => (Identifier::Hardware, 0),
        ClientId::Octets(id) => {
            let (span, next) = write(id, values, 0);
            (Identifier::Octets(span), next)
        }
    }
}

/// [`write_maybe`], four big-endian octets for each address.
fn write_addresses(x: Option<&[Ipv4Addr]>, values: &mut [u8], at: usize) -> (Option<Span>, usize) {
    let Some(x) = x else {
        return (None, at);
    };
    let mut i = 0;
    while i < x.len() {
        let _ = write(&x[i].octets(), values, at + 4 * i);
        i += 1;
    }
    let length = 4 * x.len();
    (Some(Span { start: at, length }), at + length)
}

/// What a list of parameters is read for.
pub(crate) trait Coded {
    fn code(&self) -> u8;
}

impl Coded for Parameter<'_> {
    fn code(&self) -> u8 {
        self.code
    }
}

/// [`write`] of the parameters' codes.
fn write_codes<T: Coded>(x: &[T], values: &mut [u8], at: usize) -> (Span, usize) {
    let mut i = 0;
    while i < x.len() {
        values[at + i] = x[i].code();
        i += 1;
    }
    let length = x.len();
    (Span { start: at, length }, at + length)
}

/// [`write`] of each list, and where it is to `rows`.
fn write_each<T: AsRef<[u8]>>(x: &[T], rows: &mut [Span], values: &mut [u8], at: usize) {
    let mut at = at;
    let mut i = 0;
    while i < x.len() {
        (rows[i], at) = write(x[i].as_ref(), values, at);
        i += 1;
    }
}

/// The value of the parameter at `row`, when it is an address.
pub(crate) fn address_at(parameters: &[Parameter<'_>], row: usize) -> Option<u32> {
    if row >= parameters.len() {
        return None;
    }
    let parameter = parameters[row];
    match parameter.value {
        Value::Addr(address) => Some(address.to_bits()),
        _ => None,
    }
}
