//! How a [`Client`] is made: [`Builder`], from [`Client::builder`].

use core::alloc::Allocator;
use core::error::Error;
use core::fmt;
use core::net::Ipv4Addr;
use core::time;

use fictionet_block::{Borrowed, DEFAULT_ALLOCATOR, DefaultAllocator};
use fictionet_core::{Ring, Time};
use fictionet_proto_dhcp::dhcp;

use crate::setup::{Coded, Settings, TimeSpan, Waits, address_at};
use crate::{
    Arenas, Client, ClientId, Hardware, HostContext, LIMIT, LeaseTime, MAX_SEND, Memory, Owned,
    Parameter, Phase, catalog_rows, configuration_code, fallback_row, host_address, owned,
    span_octets,
};

/// The most octets of a hardware address (RFC 2131 section 2, 'chaddr').
pub(crate) const HARDWARE_MOST: usize = 16;
/// The least octets of a client identifier (RFC 2132 section 9.14).
const CLIENT_ID_LEAST: usize = 2;
/// The least size of a message a client takes (RFC 2132 section 9.10).
const MESSAGE_LEAST: u16 = 576;
/// The least interval of TCP keepalives, two hours (RFC 1122 section
/// 4.2.3.6).
pub(crate) const KEEPALIVE_LEAST_S: u32 = 7200;
/// The longest lease that ends: 0xffffffff means no end (RFC 2132 section
/// 9.2).
pub(crate) const LEASE_MOST_S: u32 = u32::MAX - 1;
/// The least offers a client chooses from.
const OFFERS_LEAST: usize = 1;
/// The least outputs that may wait: three of one input, and three of the
/// deadlines that never wait for room.
const OUTPUTS_LEAST: usize = 6;

/// How much a client holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// The offers it collects before it chooses one: at least 1.
    pub offers: usize,
    /// The outputs that wait for [`Client::give`]: at least 6.
    pub outputs: usize,
}

/// How long each part of the [`Arenas`] is, from [`Builder::layout`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    pub offers: usize,
    pub outputs: usize,
    pub values: usize,
    pub vendors: usize,
    pub scratch: usize,
}

/// A client to make, from [`Client::builder`].
///
/// Each method is an optional setting. [`build`](Self::build) then makes the
/// client on memory from an allocator, [`build_in`](Self::build_in) in memory
/// you declare.
///
/// ```
/// use fictionet_engine_dhcp::{Client, Hardware, Limits, Owned};
///
/// # fn main() -> Result<(), fictionet_engine_dhcp::BuildError> {
/// let hardware = Hardware::Ethernet([2, 0, 0, 0, 0, 1]);
/// let limits = Limits { offers: 2, outputs: 8 };
/// let client: Client<Vec<u8>, Owned> = Client::builder(hardware, limits)
///     .request_list(&[1, 3, 6]) // subnet mask, routers, DNS servers
///     .build(fictionet_core::Time(0))?;
/// # Ok(())
/// # }
/// ```
///
/// You never write the type parameter `A`: [`allocator`](Self::allocator) sets
/// it.
#[must_use = "a builder makes nothing until build or build_in"]
#[derive(Clone, Debug)]
pub struct Builder<'a, A = DefaultAllocator> {
    limits: Limits,
    settings: Settings<'a>,
    allocator: A,
}

impl Client<&[u8], Owned<Borrowed<'_>>> {
    /// Starts a client of the interface with the address `hardware`, with the
    /// default of every optional setting.
    ///
    /// The buffer of a received message is of the type you give to
    /// [`take_below`](Client::take_below).
    pub const fn builder(hardware: Hardware<'_>, limits: Limits) -> Builder<'_> {
        Builder {
            limits,
            settings: Settings {
                hardware,
                client_id: ClientId::Absent,
                request_list: None,
                vendor_class: None,
                recognized_vendors: &[],
                requested_address: None,
                requested_lease: None,
                known_server: None,
                message_bytes: MESSAGE_LEAST,
                hears_unicast_unconfigured: false,
                host: HostContext::STANDARD,
                defaults: &[],
                accept_servers: None,
                require_options: &[],
                lease_least: LeaseTime::Ends(time::Duration::ZERO),
                collect_offers: TimeSpan {
                    seconds: 0,
                    nanoseconds: 0,
                },
                request_attempts: 4,
                reboot_fallback: true,
                sequential_identifiers: false,
                new_identifier_on_retry: false,
                bound_lease_least: TimeSpan {
                    seconds: 20,
                    nanoseconds: 0,
                },
                nak_backoff_most: TimeSpan {
                    seconds: 60,
                    nanoseconds: 0,
                },
            },
            allocator: DEFAULT_ALLOCATOR,
        }
    }
}

/// Settings. The client copies each list into its own memory.
impl<'a, A> Builder<'a, A> {
    /// What the client calls itself. By default
    /// [`Absent`](ClientId::Absent): servers know it by its hardware address.
    pub const fn client_id(mut self, id: ClientId<'a>) -> Self {
        self.settings.client_id = id;
        self
    }

    /// The options to ask servers for (RFC 2132 section 9.8), by code: at
    /// least one, and one other than 51, 58 and 59, which a DHCPINFORM leaves
    /// out. By default none.
    pub const fn request_list(mut self, codes: &'a [u8]) -> Self {
        self.settings.request_list = Some(codes);
        self
    }

    /// The vendor class to send (RFC 2132 section 9.13), at least one octet.
    /// By default none.
    pub const fn vendor_class(mut self, class: &'a [u8]) -> Self {
        self.settings.vendor_class = Some(class);
        self
    }

    /// The vendor classes whose vendor-specific information (option 43) the
    /// client takes (RFC 2132 section 8.4). By default none.
    pub const fn recognized_vendors(mut self, classes: &'a [&'a [u8]]) -> Self {
        self.settings.recognized_vendors = classes;
        self
    }

    /// The address to ask for. By default none.
    pub const fn requested_address(mut self, address: Ipv4Addr) -> Self {
        self.settings.requested_address = Some(address);
        self
    }

    /// The lease to ask for, which may have no end. By default none.
    pub const fn requested_lease(mut self, lease: LeaseTime) -> Self {
        self.settings.requested_lease = Some(lease);
        self
    }

    /// A server to ask first, before the client asks all by broadcast (RFC
    /// 2131 section 4.4.4). By default none.
    pub const fn known_server(mut self, address: Ipv4Addr) -> Self {
        self.settings.known_server = Some(address);
        self
    }

    /// The longest message the client takes, in octets: at least 576, the
    /// default. Servers learn it from the client's messages (RFC 2132 section
    /// 9.10).
    pub const fn message_bytes(mut self, bytes: u16) -> Self {
        self.settings.message_bytes = bytes;
        self
    }

    /// Whether the interface hears a message to its hardware address before
    /// it has an IP address. By default false: servers are asked to
    /// broadcast, which always arrives (RFC 2131 section 4.1).
    pub const fn hears_unicast_unconfigured(mut self, hears: bool) -> Self {
        self.settings.hears_unicast_unconfigured = hears;
        self
    }

    /// What the host can do, which decides the parameters it falls back on
    /// (RFC 2131 Appendix A). By default [`HostContext::STANDARD`].
    pub const fn host(mut self, host: HostContext) -> Self {
        self.settings.host = host;
        self
    }

    /// The parameters to fall back on where a server gives none, before those
    /// of [`host`](Self::host). By default none.
    pub const fn defaults(mut self, parameters: &'a [Parameter<'a>]) -> Self {
        self.settings.defaults = parameters;
        self
    }

    /// The only servers whose offers the client takes. By default any.
    pub const fn accept_servers(mut self, addresses: &'a [Ipv4Addr]) -> Self {
        self.settings.accept_servers = Some(addresses);
        self
    }

    /// The options an offer must carry, by code. By default none.
    pub const fn require_options(mut self, codes: &'a [u8]) -> Self {
        self.settings.require_options = codes;
        self
    }

    /// The shortest lease an offer may give. By default zero seconds.
    pub const fn lease_least(mut self, lease: LeaseTime) -> Self {
        self.settings.lease_least = lease;
        self
    }

    /// How long the client waits for more offers after the first good one, in
    /// milliseconds: a part of one counts as a whole one. By default zero: it
    /// takes the first.
    pub const fn collect_offers(mut self, wait: time::Duration) -> Self {
        self.settings.collect_offers = TimeSpan::of(wait);
        self
    }

    /// How often the client sends a DHCPREQUEST that stays unanswered before
    /// it starts again: at least once. By default 4 times (RFC 2131 section
    /// 3.1 step 5).
    pub const fn request_attempts(mut self, attempts: u64) -> Self {
        self.settings.request_attempts = attempts;
        self
    }

    /// Whether the client goes on with a remembered lease that has not ended
    /// when no server answers after a reboot (RFC 2131 section 3.2 step 3).
    /// By default true.
    pub const fn reboot_fallback(mut self, falls_back: bool) -> Self {
        self.settings.reboot_fallback = falls_back;
        self
    }

    /// Whether a transaction identifier is the one before plus one. By
    /// default false: it is drawn at random (RFC 2131 section 4.1).
    pub const fn sequential_identifiers(mut self, sequential: bool) -> Self {
        self.settings.sequential_identifiers = sequential;
        self
    }

    /// Whether a message sent again has a new transaction identifier. By
    /// default false: it keeps the one it had (RFC 2131 section 4.1).
    pub const fn new_identifier_on_retry(mut self, new: bool) -> Self {
        self.settings.new_identifier_on_retry = new;
        self
    }

    /// The shortest lease the client binds, in seconds: a part of one counts
    /// as a whole one. A server's shorter lease is raised to it. By default 20
    /// seconds, as dhcpcd's `DHCP_MIN_LEASE`.
    pub const fn bound_lease_least(mut self, lease: time::Duration) -> Self {
        self.settings.bound_lease_least = TimeSpan::of(lease);
        self
    }

    /// The longest wait a run of DHCPNAKs adds before the client starts
    /// again, in milliseconds: a part of one counts as a whole one. The first
    /// DHCPNAK adds none, the next a second, and each after it twice the one
    /// before, up to this. A DHCPACK ends the run. By default 60 seconds, as
    /// dhcpcd's `NAKOFF_MAX`.
    ///
    /// The one to ten seconds of RFC 2131 section 4.4.1 come after it.
    pub const fn nak_backoff_most(mut self, wait: time::Duration) -> Self {
        self.settings.nak_backoff_most = TimeSpan::of(wait);
        self
    }

    /// Takes the client's memory from an allocator of yours, and gives it back
    /// when the client is dropped. Without this it is the global allocator.
    ///
    /// Each part holds a clone of `allocator`. If yours is large or has state
    /// of its own, pass a reference to it.
    pub fn allocator<A2: Allocator + Clone>(self, allocator: A2) -> Builder<'a, A2> {
        Builder {
            limits: self.limits,
            settings: self.settings,
            allocator,
        }
    }

    /// Makes the client, stopped until [`Command::Boot`](crate::Command::Boot).
    /// Give the opening time in milliseconds on the clock used for steps
    /// and packet arrivals. The client takes all its memory here, and none later.
    ///
    /// # Errors
    ///
    /// - [`BuildError::Allocation`]: there is not enough memory. What the
    ///   allocator had granted has gone back to it.
    /// - The others name the setting that is wrong.
    pub fn build<B: Clone>(self, now: Time) -> Result<Client<B, Owned<A>>, BuildError>
    where
        A: Allocator + Clone,
    {
        match owned::arenas(&self.layout(), &self.allocator) {
            Ok(arenas) => self.build_in(now, arenas),
            Err(_) => Err(BuildError::Allocation),
        }
    }

    /// How long each part of the memory is that [`build_in`](Self::build_in)
    /// takes, and [`build`](Self::build) asks for.
    ///
    /// Its lists take one octet for each code and four for each address.
    #[must_use]
    pub const fn layout(&self) -> Layout {
        Layout {
            offers: self.limits.offers,
            outputs: self.limits.outputs,
            values: self.settings.octets(),
            vendors: self.settings.recognized_vendors.len(),
            // An option value is never longer than the message it is read
            // from, and the client reads every message the codec decodes.
            scratch: dhcp::MAX_MESSAGE,
        }
    }

    /// Makes the client in `arenas`, stopped until
    /// [`Command::Boot`](crate::Command::Boot). It allocates nothing.
    ///
    /// ```
    /// use fictionet_engine_dhcp::server::Span;
    /// use fictionet_engine_dhcp::{
    ///     Arenas, Builder, Client, Hardware, Layout, Limits, Memory, Offer, Output,
    /// };
    ///
    /// const HARDWARE: Hardware = Hardware::Ethernet([2, 0, 0, 0, 0, 1]);
    /// const LIMITS: Limits = Limits { offers: 2, outputs: 8 };
    /// const CLIENT: Builder = Client::builder(HARDWARE, LIMITS).request_list(&[1, 3, 6]);
    /// const SIZE: Layout = CLIENT.layout();
    ///
    /// struct Arrays;
    /// impl<B> Memory<B> for Arrays {
    ///     type Offers = [Option<Offer<B>>; SIZE.offers];
    ///     type Outputs = [Option<Output<B>>; SIZE.outputs];
    ///     type Values = [u8; SIZE.values];
    ///     type Vendors = [Span; SIZE.vendors];
    ///     type Scratch = [u8; SIZE.scratch];
    /// }
    ///
    /// # fn main() -> Result<(), fictionet_engine_dhcp::BuildError> {
    /// let client = CLIENT.build_in(fictionet_core::Time(0), Arenas::<&[u8], Arrays> {
    ///     offers: [const { None }; SIZE.offers],
    ///     outputs: [const { None }; SIZE.outputs],
    ///     values: [0; SIZE.values],
    ///     vendors: [Span { start: 0, length: 0 }; SIZE.vendors],
    ///     scratch: [0; SIZE.scratch],
    /// })?;
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// As [`build`](Self::build), but [`BuildError::TableLength`] in place of
    /// [`Allocation`](BuildError::Allocation).
    pub fn build_in<B, M: Memory<B>>(
        self,
        now: Time,
        arenas: Arenas<B, M>,
    ) -> Result<Client<B, M>, BuildError> {
        let waits = self.checked()?;
        let needed = self.layout();
        table(Table::Offers, arenas.offers.as_ref().len(), needed.offers)?;
        table(
            Table::Outputs,
            arenas.outputs.as_ref().len(),
            needed.outputs,
        )?;
        table(Table::Values, arenas.values.as_ref().len(), needed.values)?;
        table(
            Table::Vendors,
            arenas.vendors.as_ref().len(),
            needed.vendors,
        )?;
        table(
            Table::Scratch,
            arenas.scratch.as_ref().len(),
            needed.scratch,
        )?;
        client(now, &self.settings, &waits, arenas, &needed)
    }

    /// Whether a client can have these settings, and its spans of time.
    fn checked(&self) -> Result<Waits, BuildError> {
        if self.limits.offers < OFFERS_LEAST {
            return Err(BuildError::Offers {
                offers: self.limits.offers,
                least: OFFERS_LEAST,
            });
        }
        if self.limits.outputs < OUTPUTS_LEAST {
            return Err(BuildError::Outputs {
                outputs: self.limits.outputs,
                least: OUTPUTS_LEAST,
            });
        }
        let settings = &self.settings;
        identity(settings)?;
        requests(settings)?;
        fallback(settings)?;
        sends_fit(settings)?;
        waits(settings)
    }
}

/// The spans of time, each when it fits.
fn waits(settings: &Settings<'_>) -> Result<Waits, BuildError> {
    let Some(collect_ms) = settings.collect_offers.milliseconds() else {
        return Err(BuildError::CollectOffers {
            seconds: settings.collect_offers.seconds,
            most: LIMIT / 1000,
        });
    };
    let Some(nak_backoff_ms) = settings.nak_backoff_most.milliseconds() else {
        return Err(BuildError::NakBackoffMost {
            seconds: settings.nak_backoff_most.seconds,
            most: LIMIT / 1000,
        });
    };
    let Some(lease_s) = settings.bound_lease_least.whole_seconds() else {
        return Err(BuildError::BoundLeaseLeast {
            seconds: settings.bound_lease_least.seconds,
            most: u32::MAX,
        });
    };
    let requested_lease = match settings.requested_lease {
        None => None,
        Some(lease) => match lease.carried() {
            Ok(lease) => Some(lease),
            Err(seconds) => {
                return Err(BuildError::RequestedLease {
                    seconds,
                    most: LEASE_MOST_S,
                });
            }
        },
    };
    let lease_least = match settings.lease_least.carried() {
        Ok(lease) => lease,
        Err(seconds) => {
            return Err(BuildError::LeaseLeast {
                seconds,
                most: LEASE_MOST_S,
            });
        }
    };
    Ok(Waits {
        requested_lease,
        lease_least,
        collect_ms,
        nak_backoff_ms,
        lease_s,
    })
}

/// Whether the table is as long as it has to be.
const fn table(table: Table, length: usize, needed: usize) -> Result<(), BuildError> {
    if length == needed {
        return Ok(());
    }
    Err(BuildError::TableLength {
        table,
        length,
        needed,
    })
}

/// A stopped client with these settings, in `arenas` of the right lengths.
fn client<B, M: Memory<B>>(
    now: Time,
    settings: &Settings<'_>,
    waits: &Waits,
    arenas: Arenas<B, M>,
    needed: &Layout,
) -> Result<Client<B, M>, BuildError> {
    let mut values = arenas.values;
    let mut vendors = arenas.vendors;
    // AsRef and AsMut can expose different lengths. Check the slices
    // used for the copy, including the sentinel for a saturated total.
    let bytes = values.as_mut();
    let rows = vendors.as_mut();
    if bytes.len() != needed.values || needed.values == usize::MAX {
        return Err(BuildError::TableLength {
            table: Table::Values,
            length: bytes.len(),
            needed: needed.values,
        });
    }
    table(Table::Vendors, rows.len(), needed.vendors)?;
    let config = settings.store(now, waits, bytes, rows);
    let codes = span_octets(values.as_ref(), config.defaults);
    // Codes 28 and 1 are not in the catalog: only an explicit default has
    // them.
    let fallback_broadcast = fallback_row(codes, 28) < codes.len();
    let fallback_mask = address_at(settings.defaults, fallback_row(codes, 1));
    let host_rows = catalog_rows(codes, &config.host);
    Ok(Client {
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
        discover_destination: Ipv4Addr::BROADCAST,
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
        offers: arenas.offers,
        outputs: Ring::new(arenas.outputs),
        config,
        host_rows,
        fallback_broadcast,
        fallback_mask,
        index: dhcp::Index::new(),
        values,
        vendors,
        scratch: arenas.scratch,
    })
}

/// The hardware address and client identifier (RFC 2131 sections 2 and 4.2,
/// RFC 2132 section 9.14): without a hardware address, a client identifier
/// and no unicast before configuration.
fn identity(settings: &Settings<'_>) -> Result<(), BuildError> {
    let hardware = settings.hardware.length();
    if hardware > HARDWARE_MOST {
        return Err(BuildError::HardwareAddress {
            octets: hardware,
            most: HARDWARE_MOST,
        });
    }
    let id = settings.client_id;
    match id {
        ClientId::Octets(id) => {
            if id.len() < CLIENT_ID_LEAST {
                return Err(BuildError::ClientId {
                    octets: id.len(),
                    least: CLIENT_ID_LEAST,
                });
            }
        }
        ClientId::Hardware | ClientId::Absent => {
            if hardware == 0 {
                return Err(BuildError::NoIdentity);
            }
        }
    }
    if (hardware == 0) & settings.hears_unicast_unconfigured {
        return Err(BuildError::NoUnicast);
    }
    Ok(())
}

/// What the client asks servers for.
fn requests(settings: &Settings<'_>) -> Result<(), BuildError> {
    let (codes, class) = (settings.request_list, settings.vendor_class);
    if let Some(codes) = codes {
        if !request_list_sound(codes) {
            return Err(BuildError::RequestList);
        }
    }
    if let Some(class) = class {
        if class.len() == 0 {
            return Err(BuildError::VendorClass);
        }
    }
    // RFC 2131 section 4.4.4: "the address of a DHCP server", so one a host
    // may have.
    if let Some(address) = settings.known_server {
        if !host_address(address.to_bits()) {
            return Err(BuildError::KnownServer { address });
        }
    }
    if settings.message_bytes < MESSAGE_LEAST {
        return Err(BuildError::MessageBytes {
            bytes: settings.message_bytes,
            least: MESSAGE_LEAST,
        });
    }
    if settings.request_attempts == 0 {
        return Err(BuildError::RequestAttempts);
    }
    Ok(())
}

/// Whether a parameter request list is one every message may carry: at
/// least one code, none of them pad (0) or end (255) (RFC 2132 section
/// 9.8: "Its minimum length is 1", "each octet is a valid DHCP option
/// code"), and one that a DHCPINFORM sent before any DHCPDISCOVER keeps
/// when it leaves out 51, 58 and 59 (RFC 2131 section 4.4.3).
fn request_list_sound(codes: &[u8]) -> bool {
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

/// The parameters the client falls back on: a keepalive interval of at least
/// two hours, and a configuration code for each explicit one (RFC 2132
/// sections 3 to 8).
fn fallback(settings: &Settings<'_>) -> Result<(), BuildError> {
    let seconds = settings.host.keepalive_interval_seconds;
    if seconds < KEEPALIVE_LEAST_S {
        return Err(BuildError::KeepaliveInterval {
            seconds,
            least: KEEPALIVE_LEAST_S,
        });
    }
    match other_code(settings.defaults) {
        Some(code) => Err(BuildError::Defaults { code }),
        None => Ok(()),
    }
}

/// The first code of `parameters` that is no configuration code.
fn other_code<T: Coded>(parameters: &[T]) -> Option<u8> {
    let mut i = 0;
    while i < parameters.len() {
        let code = parameters[i].code();
        if !configuration_code(code) {
            return Some(code);
        }
        i += 1;
    }
    None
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

/// The octets of the option a list becomes, none when absent.
const fn list_octets(list: Option<&[u8]>) -> usize {
    match list {
        Some(octets) => option_octets(octets.len()),
        None => 0,
    }
}

/// The octets of option 61.
const fn id_octets(id: ClientId<'_>, hardware: usize) -> usize {
    match id {
        ClientId::Octets(id) => option_octets(id.len()),
        ClientId::Hardware => option_octets(1 + hardware),
        ClientId::Absent => 0,
    }
}

/// The octets of option 51.
const fn lease_octets(lease: Option<LeaseTime>) -> usize {
    match lease {
        Some(_) => 6,
        None => 0,
    }
}

/// That every message the client sends fits [`MAX_SEND`] octets. Each takes
/// the 240 octets before the options, option 53 and the client identifier
/// (61), and 'end'. The longest of the rest is a DHCPREQUEST selecting an
/// offer (50, 54, 51 when a lease is requested, 55, 57 and 60) or a
/// DHCPDECLINE (50, 54 and 56 holding "Address in use").
fn sends_fit(settings: &Settings<'_>) -> Result<(), BuildError> {
    let id = id_octets(settings.client_id, settings.hardware.length());
    let lease = lease_octets(settings.requested_lease);
    let lists = list_octets(settings.request_list) + list_octets(settings.vendor_class);
    let select = 16 + lease + lists;
    let decline = 28;
    let rest = if select > decline { select } else { decline };
    let bytes = dhcp::MIN_MESSAGE + 4 + id + rest;
    if bytes > MAX_SEND {
        return Err(BuildError::SendTooLong {
            bytes,
            most: MAX_SEND,
        });
    }
    Ok(())
}

/// Why no client was made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuildError {
    /// [`Limits::offers`] is too small.
    Offers { offers: usize, least: usize },
    /// [`Limits::outputs`] is too small.
    Outputs { outputs: usize, least: usize },
    /// The address of [`Hardware::Other`] is too long.
    HardwareAddress { octets: usize, most: usize },
    /// There is no hardware address, and no [`Builder::client_id`] of octets
    /// in its place: a server could not know the client.
    NoIdentity,
    /// [`Builder::client_id`] is too short.
    ClientId { octets: usize, least: usize },
    /// [`Builder::hears_unicast_unconfigured`] is set, but there is no
    /// hardware address to send to.
    NoUnicast,
    /// [`Builder::request_list`] is empty, has code 0 or 255, or has none but
    /// 51, 58 and 59.
    RequestList,
    /// [`Builder::vendor_class`] is empty.
    VendorClass,
    /// [`Builder::requested_lease`] is too long for a lease that ends.
    RequestedLease { seconds: u64, most: u32 },
    /// [`Builder::lease_least`] is too long for a lease that ends.
    LeaseLeast { seconds: u64, most: u32 },
    /// [`Builder::known_server`] is an address no host has.
    KnownServer { address: Ipv4Addr },
    /// [`Builder::message_bytes`] is too small.
    MessageBytes { bytes: u16, least: u16 },
    /// [`Builder::request_attempts`] is zero.
    RequestAttempts,
    /// [`HostContext::keepalive_interval_seconds`] is too small.
    KeepaliveInterval { seconds: u32, least: u32 },
    /// [`Builder::defaults`] has a code that is no configuration parameter.
    Defaults { code: u8 },
    /// [`Builder::collect_offers`] is too long.
    CollectOffers { seconds: u64, most: u64 },
    /// [`Builder::nak_backoff_most`] is too long.
    NakBackoffMost { seconds: u64, most: u64 },
    /// [`Builder::bound_lease_least`] is too long.
    BoundLeaseLeast { seconds: u64, most: u32 },
    /// The client identifier, the request list and the vendor class do not fit
    /// one message: it would have at least `bytes` octets.
    SendTooLong { bytes: usize, most: usize },
    /// There is not enough memory: the allocator refused. What it had granted
    /// for this client has gone back to it.
    Allocation,
    /// A part of the [`Arenas`] given to [`Builder::build_in`] does not have
    /// the length it needs.
    TableLength {
        table: Table,
        length: usize,
        needed: usize,
    },
}

/// One of the parts of [`Arenas`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Table {
    Offers,
    Outputs,
    Values,
    Vendors,
    Scratch,
}

impl fmt::Display for BuildError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Offers { offers, least } => {
                write!(f, "room for {offers} offers, where {least} is the least")
            }
            Self::Outputs { outputs, least } => {
                write!(f, "room for {outputs} outputs, where {least} is the least")
            }
            Self::HardwareAddress { octets, most } => write!(
                f,
                "a hardware address of {octets} octets, where {most} is the most"
            ),
            Self::NoIdentity => {
                f.write_str("neither a hardware address nor octets as a client identifier")
            }
            Self::ClientId { octets, least } => write!(
                f,
                "a client identifier of {octets} octets, where {least} is the least"
            ),
            Self::NoUnicast => f.write_str("unicast to a client with no hardware address"),
            Self::RequestList => f.write_str(
                "a request list that is empty, has code 0 or 255, or has none but 51, 58 and 59",
            ),
            Self::VendorClass => f.write_str("an empty vendor class"),
            Self::RequestedLease { seconds, most } => write!(
                f,
                "a requested lease of {seconds} seconds, where {most} is the most"
            ),
            Self::LeaseLeast { seconds, most } => write!(
                f,
                "a least lease of {seconds} seconds, where {most} is the most"
            ),
            Self::KnownServer { address } => {
                write!(f, "a known server at {address}, an address no host has")
            }
            Self::MessageBytes { bytes, least } => write!(
                f,
                "messages of at most {bytes} octets, where {least} is the least"
            ),
            Self::RequestAttempts => f.write_str("no attempts at a request"),
            Self::KeepaliveInterval { seconds, least } => write!(
                f,
                "a keepalive interval of {seconds} seconds, where {least} is the least"
            ),
            Self::Defaults { code } => {
                write!(f, "a default for option {code}, which is no parameter")
            }
            Self::CollectOffers { seconds, most } => write!(
                f,
                "a wait for offers of {seconds} seconds, where {most} is the most"
            ),
            Self::NakBackoffMost { seconds, most } => write!(
                f,
                "a wait after refusals of {seconds} seconds, where {most} is the most"
            ),
            Self::BoundLeaseLeast { seconds, most } => write!(
                f,
                "a shortest lease of {seconds} seconds, where {most} is the most"
            ),
            Self::SendTooLong { bytes, most } => write!(
                f,
                "a message of {bytes} octets or more, where {most} is the most"
            ),
            Self::Allocation => f.write_str("the allocator refused memory for the DHCP client"),
            Self::TableLength {
                table,
                length,
                needed,
            } => write!(
                f,
                "{length} places for {table}, where the client needs {needed}"
            ),
        }
    }
}

impl fmt::Display for Table {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Offers => "offers",
            Self::Outputs => "outputs",
            Self::Values => "octets of the settings' lists",
            Self::Vendors => "recognized vendor classes",
            Self::Scratch => "octets of joined options",
        })
    }
}

impl Error for BuildError {}
