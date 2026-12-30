//! The DHCP server (RFC 2131 sections 3, 4.1 and 4.3, RFC 2132, RFC 6842
//! section 3), the server side of `rfc/dhcp`'s `ServerStep`. No I/O and
//! no allocation: the caller hands in each received datagram, the address
//! of the interface it came in on, and a buffer for the reply; the server
//! answers with the reply's length and destination, and says what the
//! caller must store before sending it.
//!
//! Memory comes from the caller. [`layout`] computes what the
//! [`Limits`] and the configuration's pools need: one row per lease and
//! per held offer, one declined row for every address of every pool and
//! the [`Limits`]' rows for addresses outside them, one place for every
//! address of every pool and two list heads per pool ([`Place`]), and the
//! joined values of the options the server reads ([`JOINED_BYTES`]).
//!
//! Cost: each received datagram takes a number of steps bounded by the
//! arenas' sizes and the configuration, not by the pools' sizes: the free
//! address a DHCPDISCOVER is offered is the first of its pool's free list
//! ([`Place`]), not found by testing the pool's addresses one by one.
//!
//! Quota: one normalized client hardware address (the 16 octets of 'chaddr'
//! with octets past 'hlen' zeroed, ignoring 'htype' and 'hlen') holds held
//! offers for at most [`Config::hardware_clients_max`] clients, and live
//! leases for at most as many; requests with 'hlen' 0 share the all-zero
//! bucket. A further client in that bucket gets no offer and no new lease
//! (RFC 2131 section 4.3.1: the server "may refuse to allocate an address
//! to a particular client even though free addresses are available").
//! Because [`Server::receive`] sees only UDP payloads and no link-layer
//! source address, arbitrary spoofed 'chaddr' floods require link-layer
//! filtering (such as switch DHCP snooping), while total server memory stays
//! bounded by [`Limits`]. The caller makes
//! each arena once and hands them to
//! [`Server::new`] as [`Arenas`]; the server allocates nothing after. The
//! configuration ([`Config`]) is read in place for the server's whole life.
//!
//! Durability (RFC 2131 section 3.1, "commits the binding for the client
//! to persistent storage and responds with a DHCPACK"): a DHCPACK comes as
//! [`Outcome::Commit`], naming the binding row the caller writes to its
//! store before it sends the reply. A restart hands the stored rows back
//! to [`Server::new`].
//!
//! Times: the clock is in milliseconds; a lease's expiry is a moment in
//! whole seconds on the same clock (RFC 2131 section 3.3: "times are to be
//! represented in units of seconds").

use core::net::Ipv4Addr;

use fictionet_proto_dhcp::dhcp;

use crate::{Duration, LIMIT};

mod acknowledge;
mod budget;
mod config;
mod notice;
mod places;
mod quota;
mod receive;
mod reply;
mod request;
mod select;
mod table;
mod upkeep;

pub use budget::REPLY_BYTES_MAX;
pub use config::{
    Authority, ClassParam, ClientParam, Config, KeyKind, KeySpan, LeaseRequests, Param, Pool, Span,
    SubnetParam, Unicast, VendorItems,
};
pub use places::{Place, Standing};
pub use request::JOINED_BYTES;

/// The longest client identity a row keeps: a 'client identifier' of up
/// to 255 octets (RFC 2132 section 9.14), or a hardware address of up to
/// 16.
pub const KEY_BYTES_MAX: usize = 255;

/// The most parameters a binding keeps: every configuration parameter of
/// one DHCPACK, at least two octets each in the 308 octets a reply's
/// options take.
pub const PARAMS_MAX: usize = 154;

/// The octets of a binding's parameters: the 308 octets of a reply's
/// options field less the code and length of each.
pub const PARAM_BYTES_MAX: usize = 308;

/// A client identity (`ClientKey`, RFC 2131 section 4.2): option 61's
/// octets, or 'htype' and the 'hlen' octets of 'chaddr'. Identities are
/// opaque (RFC 2132 section 9.14): compared octet for octet.
#[derive(Clone, Copy, Debug)]
pub struct Key {
    pub kind: KeyKind,
    /// 'htype' for a hardware key, 0 for a client identifier.
    pub htype: u8,
    pub length: usize,
    pub octets: [u8; KEY_BYTES_MAX],
}

impl Key {
    /// No identity: the value of a row not yet written.
    pub const EMPTY: Self = Self {
        kind: KeyKind::Hardware,
        htype: 0,
        length: 0,
        octets: [0; KEY_BYTES_MAX],
    };
}

/// A client's hardware address: 'htype' and the first `length` octets
/// of 'chaddr' (RFC 2131 section 2), `length` at most 16.
#[derive(Clone, Copy, Debug)]
pub struct Hardware {
    pub htype: u8,
    pub length: u8,
    pub octets: [u8; 16],
}

impl Hardware {
    /// No hardware address ('hlen' 0): maps to the all-zero quota bucket.
    pub const EMPTY: Self = Self {
        htype: 0,
        length: 0,
        octets: [0; 16],
    };
}

/// Whether a lease is live or was given back (`Binding.released`, RFC 2131
/// section 4.3.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeaseState {
    Live,
    Released,
}

/// One stored parameter: option `code`, whose value is `length` octets of
/// [`Params::octets`] from `start`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stored {
    pub code: u8,
    pub start: u16,
    pub length: u8,
}

/// The configuration parameters recorded for a client (`Binding.params`,
/// RFC 2131 section 4.3.1 "parameters from the existing binding"): those of
/// the last DHCPACK.
#[derive(Clone, Copy, Debug)]
pub struct Params {
    pub count: usize,
    pub entries: [Stored; PARAMS_MAX],
    pub octets: [u8; PARAM_BYTES_MAX],
}

impl Params {
    /// No parameters.
    pub const EMPTY: Self = Self {
        count: 0,
        entries: [Stored {
            code: 0,
            start: 0,
            length: 0,
        }; PARAMS_MAX],
        octets: [0; PARAM_BYTES_MAX],
    };
}

/// A binding (`Dhcp.Binding`, RFC 2131 sections 2.1, 3.1 and 4.3): a
/// client's address on one pool's subnet, the lease's expiry, and the
/// parameters it was given.
#[derive(Clone, Copy, Debug)]
pub struct Binding {
    /// The pool whose subnet scopes the client's identity (RFC 2131
    /// section 2.1).
    pub pool: usize,
    pub key: Key,
    /// The hardware address of the message that made the binding.
    pub hardware: Hardware,
    pub address: Ipv4Addr,
    /// The second the lease ends, on the server's clock; `None` for an
    /// infinite lease.
    pub expires_s: Option<u64>,
    pub state: LeaseState,
    pub params: Params,
}

impl Binding {
    /// The value of a row not yet written.
    pub const EMPTY: Self = Self {
        pool: 0,
        key: Key::EMPTY,
        hardware: Hardware::EMPTY,
        address: Ipv4Addr::UNSPECIFIED,
        expires_s: None,
        state: LeaseState::Released,
        params: Params::EMPTY,
    };
}

/// An address held for the client it was offered to (RFC 2131 sections
/// 4.3.1 and 4.3.2: "servers SHOULD NOT reuse offered addresses"), with
/// what the DHCPOFFER gave: the DHCPACK to the client's answer carries the
/// same lease and no configuration parameter that conflicts with the
/// offer's (RFC 2131 section 3.1 step 4).
#[derive(Clone, Copy, Debug)]
pub struct Offer {
    pub pool: usize,
    pub key: Key,
    /// The hardware address of the DHCPDISCOVER.
    pub hardware: Hardware,
    pub address: Ipv4Addr,
    /// The 'xid' of the DHCPDISCOVER, which the DHCPOFFER carries (RFC
    /// 2131 Table 3). A retransmission can have a different identifier.
    pub xid: u32,
    /// The lease the DHCPOFFER gave.
    pub lease: Duration,
    /// The configuration parameters the DHCPOFFER carried.
    pub params: Params,
    /// Held while the clock is before this moment, in milliseconds.
    pub held_until_ms: u64,
}

impl Offer {
    /// The value of a row not yet written.
    pub const EMPTY: Self = Self {
        pool: 0,
        key: Key::EMPTY,
        hardware: Hardware::EMPTY,
        address: Ipv4Addr::UNSPECIFIED,
        xid: 0,
        lease: Duration::Infinity,
        params: Params::EMPTY,
        held_until_ms: 0,
    };
}

/// An address marked not available (RFC 2131 section 4.3.3), and when, in
/// seconds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Declined {
    pub address: Ipv4Addr,
    pub at_s: u64,
}

/// Every arena of one server, named by one type.
pub trait Memory: Sized {
    /// The bindings: a table arena, one row per lease.
    type Bindings: AsRef<[Binding]> + AsMut<[Binding]>;
    /// The held offers: a table arena.
    type Offers: AsRef<[Offer]> + AsMut<[Offer]>;
    /// The addresses marked not available: a table arena.
    type Declined: AsRef<[Declined]> + AsMut<[Declined]>;
    /// The pools' addresses and their free lists: a table arena.
    type Places: AsRef<[Place]> + AsMut<[Place]>;
    /// The joined values of the options a received message carries (RFC
    /// 3396 section 7): an octet arena of at least [`JOINED_BYTES`].
    type Joined: AsRef<[u8]> + AsMut<[u8]>;
}

/// How many of each thing the server keeps.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    pub leases: usize,
    pub offers: usize,
    /// Declined addresses outside every pool (RFC 2131 section 4.3.3: the
    /// server marks whatever address a client declines). Every address of
    /// every pool has a declined row besides these.
    pub declined: usize,
}

/// What [`Limits`] and a configuration need: places in each table arena,
/// and octets of the joined-value arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    pub bindings: usize,
    pub offers: usize,
    pub declined: usize,
    pub places: usize,
    pub joined: usize,
}

/// What `limits` need on the pools `pools`. `None` when the declined rows
/// or the places do not fit a `usize`.
#[must_use]
pub const fn layout(limits: &Limits, pools: &[Pool]) -> Option<Layout> {
    let addresses = config::pool_addresses(pools);
    if addresses > usize::MAX as u64 {
        return None;
    }
    let inside = addresses as usize;
    if limits.declined > usize::MAX - inside {
        return None;
    }
    let heads = pools.len();
    if heads > (usize::MAX - inside) / 2 {
        return None;
    }
    Some(Layout {
        bindings: limits.leases,
        offers: limits.offers,
        declined: inside + limits.declined,
        places: inside + 2 * heads,
        joined: JOINED_BYTES,
    })
}

/// One value of each arena of `M`, handed to the server once.
pub struct Arenas<M: Memory> {
    pub bindings: M::Bindings,
    pub offers: M::Offers,
    pub declined: M::Declined,
    pub places: M::Places,
    pub joined: M::Joined,
}

impl<M: Memory> Clone for Arenas<M>
where
    M::Bindings: Clone,
    M::Offers: Clone,
    M::Declined: Clone,
    M::Places: Clone,
    M::Joined: Clone,
{
    fn clone(&self) -> Self {
        Self {
            bindings: self.bindings.clone(),
            offers: self.offers.clone(),
            declined: self.declined.clone(),
            places: self.places.clone(),
            joined: self.joined.clone(),
        }
    }
}

/// Rows of the arenas the caller restores from its store after a restart:
/// the first `bindings` binding rows and the first `declined` declined
/// rows hold what was stored.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Restored {
    pub bindings: usize,
    pub declined: usize,
}

/// Where a reply goes (`Dest`, RFC 2131 section 4.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dest {
    /// The IP source: the server's own address on the client's subnet.
    pub source: Ipv4Addr,
    pub destination: Ipv4Addr,
    pub port: u16,
    pub link: Link,
}

/// The link-layer destination of a reply.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Link {
    /// The link-layer broadcast address.
    Broadcast,
    /// The ordinary resolution of the IP destination.
    Resolve,
    /// The client's hardware address: its first `length` octets.
    Hardware { length: u8, address: [u8; 16] },
}

/// What one received datagram did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// Not taken, nothing changed: the reply buffer is shorter than
    /// [`REPLY_BYTES_MAX`]; the datagram is not a DHCP message (the codec
    /// does not decode it) or not one a client sends; a DHCPINFORM's
    /// client identifier is longer than [`Config::client_id_bytes_max`];
    /// or a DHCPDECLINE names an address outside every pool and the
    /// declined rows for such addresses ([`Limits::declined`]) are all in
    /// use.
    Refused,
    /// Taken, with no reply.
    Silent,
    /// Send the first `length` octets of the reply buffer to `dest`.
    Reply { length: usize, dest: Dest },
    /// Write binding row `row` (and the declined rows) to the store, then
    /// send the first `length` octets of the reply buffer to `dest`.
    Commit {
        row: usize,
        length: usize,
        dest: Dest,
    },
    /// `address` is marked not available (RFC 2131 section 4.3.3: the
    /// server "SHOULD notify the local system administrator"). Write the
    /// bindings and declined rows to the store.
    Declined { address: Ipv4Addr },
    /// The client gave back `address` (RFC 2131 section 4.3.4). Write the
    /// bindings to the store.
    Released { address: Ipv4Addr },
}

/// The server. Hot fields first.
///
/// A clone copies the mutable arenas and shares the borrowed configuration.
pub struct Server<'c, M: Memory> {
    now_ms: u64,
    bindings_len: usize,
    offers_len: usize,
    declined_len: usize,
    /// How many declined rows may hold addresses outside every pool: the
    /// declined arena less a row per pool address.
    declined_outside_max: usize,
    /// The row of the first list head in the places arena: the number of
    /// pool addresses.
    heads: usize,
    config: Config<'c>,
    arenas: Arenas<M>,
}

impl<M: Memory> Clone for Server<'_, M>
where
    Arenas<M>: Clone,
{
    fn clone(&self) -> Self {
        Self {
            now_ms: self.now_ms,
            bindings_len: self.bindings_len,
            offers_len: self.offers_len,
            declined_len: self.declined_len,
            declined_outside_max: self.declined_outside_max,
            heads: self.heads,
            config: self.config,
            arenas: self.arenas.clone(),
        }
    }
}

impl<'c, M: Memory> Server<'c, M> {
    /// A server on `config` at `now_ms`, its bindings and declined
    /// addresses the `restored` rows of `arenas` (RFC 2131 section 3.3: the
    /// clock and the leases survive a restart). `None` when the
    /// configuration is not sound (`config::sound`), the clock is past
    /// [`LIMIT`], an arena is smaller than [`layout`] says, or a restored
    /// row is not one this server writes.
    pub fn new(
        config: Config<'c>,
        arenas: Arenas<M>,
        now_ms: u64,
        restored: Restored,
    ) -> Option<Self> {
        if now_ms > LIMIT {
            return None;
        }
        if !config::sound(config) {
            return None;
        }
        if arenas.joined.as_ref().len() < JOINED_BYTES {
            return None;
        }
        let rows = arenas.declined.as_ref().len() as u64;
        let inside = config::pool_addresses(config.pools);
        if rows < inside {
            return None;
        }
        let outside_max = (rows - inside) as usize;
        let heads = inside as usize;
        let lists = 2 * config.pools.len() as u64;
        if (arenas.places.as_ref().len() as u64) < inside + lists {
            return None;
        }
        let now_s = now_ms / 1000;
        if !table::bindings_sound(config, arenas.bindings.as_ref(), restored.bindings, now_s) {
            return None;
        }
        if !table::declined_sound(arenas.declined.as_ref(), restored.declined, now_s) {
            return None;
        }
        let outside =
            table::outside_rows(arenas.declined.as_ref(), restored.declined, config.pools);
        if outside > outside_max {
            return None;
        }
        let mut built = Self {
            now_ms,
            bindings_len: restored.bindings,
            offers_len: 0,
            declined_len: restored.declined,
            declined_outside_max: outside_max,
            heads,
            config,
            arenas,
        };
        built.build_places();
        Some(built)
    }

    /// The clock, in milliseconds.
    pub const fn now_ms(&self) -> u64 {
        self.now_ms
    }

    /// The configuration.
    pub const fn config(&self) -> Config<'c> {
        self.config
    }

    /// The bindings, live and kept (RFC 2131 sections 3.1 and 4.3.4).
    pub fn bindings(&self) -> &[Binding] {
        &self.arenas.bindings.as_ref()[..self.bindings_len]
    }

    /// The held offers.
    pub fn offers(&self) -> &[Offer] {
        &self.arenas.offers.as_ref()[..self.offers_len]
    }

    /// The addresses marked not available.
    pub fn declined(&self) -> &[Declined] {
        &self.arenas.declined.as_ref()[..self.declined_len]
    }

    /// `ServerTickStep`: `elapsed_ms` have passed. Offers past their hold
    /// are let go; a declined address whose probation is over may be used
    /// again (RFC 2131 section 4.3.3). Bindings are kept: a lease past its
    /// expiry is no longer live, and is kept as the client's previous
    /// address (RFC 2131 section 4.3.1). `false`, with nothing changed,
    /// when the clock would pass [`LIMIT`].
    pub fn tick(&mut self, elapsed_ms: u64) -> bool {
        if elapsed_ms > LIMIT - self.now_ms {
            return false;
        }
        let before_s = self.now_ms / 1000;
        let now = self.now_ms + elapsed_ms;
        self.now_ms = now;
        self.unmark_expired(before_s, now / 1000);
        self.unmark_ended_offers(now);
        let held = self.offers_len;
        self.offers_len = table::drop_offers(self.arenas.offers.as_mut(), held, now);
        let probation = self.config.decline_probation_s;
        self.unmark_probation_over(now / 1000, probation);
        let declined = self.declined_len;
        self.declined_len = table::drop_declined(
            self.arenas.declined.as_mut(),
            declined,
            now / 1000,
            probation,
        );
        true
    }

    /// RFC 2131 section 4.3: the server receives `payload`, a UDP payload
    /// sent to port 67, on the interface whose address is `interface`
    /// (`rxIface`). A reply is written to the front of `out`.
    ///
    /// A selecting request can be sent again with a different transaction
    /// identifier. The server matches its client, subnet and requested
    /// address to the held offer. Once the hold ends, only a live lease
    /// of that address for the same client can support the retry.
    /// For options configurable by vendor class, the request must
    /// independently select the returned value. The expired offer can
    /// no longer tell us whether the client saw the old class values.
    pub fn receive(&mut self, payload: &[u8], interface: Ipv4Addr, out: &mut [u8]) -> Outcome {
        if out.len() < REPLY_BYTES_MAX {
            return Outcome::Refused;
        }
        let request = match request::Request::read(payload, self.arenas.joined.as_mut()) {
            Some(r) => r,
            None => return Outcome::Refused,
        };
        let kind = request.kind;
        match kind {
            dhcp::MessageType::Discover => self.discover(&request, interface.to_bits(), out),
            dhcp::MessageType::Request => self.request(&request, interface.to_bits(), out),
            dhcp::MessageType::Decline => self.decline(&request, interface.to_bits()),
            dhcp::MessageType::Release => self.release(&request, interface.to_bits()),
            dhcp::MessageType::Inform => self.inform(&request, out),
            _ => Outcome::Silent,
        }
    }
}
