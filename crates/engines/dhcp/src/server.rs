//! The DHCP server (RFC 2131 sections 3, 4.1 and 4.3, RFC 2132, RFC 6842
//! section 3), the server side of `rfc/dhcp`'s `ServerStep`. No I/O and
//! no allocation: the caller hands in each received datagram, the address
//! of the interface it came in on, and a buffer for the reply; the server
//! answers with the reply's length and destination, and says what the
//! caller must store before sending it.
//!
//! [`Server::builder`] makes one. It takes all its memory then, one row for
//! each lease and each held offer, and rows for every address of every pool,
//! and copies the settings into it. It allocates nothing after.
//!
//! Cost: each received datagram takes a number of steps bounded by the
//! arenas' sizes and the configuration, not by the pools' sizes: the free
//! address a DHCPDISCOVER is offered is the first of its pool's free list
//! ([`Place`]), not found by testing the pool's addresses one by one.
//!
//! Quota: one normalized client hardware address (the 16 octets of 'chaddr'
//! with octets past 'hlen' zeroed, ignoring 'htype' and 'hlen') holds held
//! offers for at most [`Builder::clients_per_hardware`] clients, and live
//! leases for at most as many; requests with 'hlen' 0 share the all-zero
//! bucket. A further client in that bucket gets no offer and no new lease
//! (RFC 2131 section 4.3.1: the server "may refuse to allocate an address
//! to a particular client even though free addresses are available").
//! Because [`Server::receive`] sees only UDP payloads and no link-layer
//! source address, arbitrary spoofed 'chaddr' floods require link-layer
//! filtering (such as switch DHCP snooping), while total server memory stays
//! bounded by [`Limits`].
//!
//! Durability (RFC 2131 section 3.1, "commits the binding for the client
//! to persistent storage and responds with a DHCPACK"): a DHCPACK comes as
//! [`Outcome::Commit`], naming the binding row the caller writes to its
//! store before it sends the reply. A restart hands the stored rows back
//! to [`Builder::bindings`] and [`Builder::declined`].
//!
//! Times: the clock is in milliseconds; a lease's expiry is a moment in
//! whole seconds on the same clock (RFC 2131 section 3.3: "times are to be
//! represented in units of seconds").

use core::net::Ipv4Addr;

use fictionet_proto_dhcp::dhcp;

use crate::LIMIT;

mod acknowledge;
mod budget;
mod builder;
mod config;
mod notice;
mod owned;
mod places;
mod quota;
mod receive;
mod reply;
mod request;
mod select;
mod setup;
mod table;
mod upkeep;

pub use budget::REPLY_BYTES_MAX;
pub use builder::{
    BindingError, BuildError, Builder, DeclinedError, Layout, ParameterError, ParameterList,
    PoolError, Table, TextError,
};
pub use config::{
    Authority, ClassParamRow, ClientParamRow, KeyKind, ParamRow, PoolRow, Span, SubnetParamRow,
};
pub use owned::Owned;
pub use places::{Place, Standing};
pub use request::JOINED_BYTES;
pub use setup::{ClassParam, ClientKey, ClientParam, Param, Pool, SubnetParam};

use config::{Config, Rules};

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
    /// The lease the DHCPOFFER gave, in seconds; `None` for an infinite one.
    pub lease_s: Option<u32>,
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
        lease_s: None,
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

impl Declined {
    /// The value of a row not yet written.
    pub const EMPTY: Self = Self {
        address: Ipv4Addr::UNSPECIFIED,
        at_s: 0,
    };
}

/// The types of the [`Arenas`]. [`Owned`] is on a heap, and
/// [`Builder::build_in`] shows one of arrays.
///
/// Arrays, `&mut [T]` and vectors do what the server needs of each type here.
/// If you write a type of your own, you have to see to this: its `as_ref` and
/// `as_mut` always return, and both give the same slice. That slice keeps its
/// length and what was last written to it: only the server changes it.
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
    /// 3396 section 7): [`JOINED_BYTES`] octets.
    type Joined: AsRef<[u8]> + AsMut<[u8]>;
    type Pools: AsRef<[PoolRow]> + AsMut<[PoolRow]>;
    /// The octets of the settings' lists.
    type Values: AsRef<[u8]> + AsMut<[u8]>;
    type Parameters: AsRef<[ParamRow]> + AsMut<[ParamRow]>;
    type ClientParameters: AsRef<[ClientParamRow]> + AsMut<[ClientParamRow]>;
    type ClassParameters: AsRef<[ClassParamRow]> + AsMut<[ClassParamRow]>;
    type SubnetParameters: AsRef<[SubnetParamRow]> + AsMut<[SubnetParamRow]>;
}

/// How much a server holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// The clients it remembers, each with its last lease.
    pub leases: usize,
    /// The addresses held for clients they were offered to.
    pub offers: usize,
    /// Declined addresses outside every pool (RFC 2131 section 4.3.3: the
    /// server marks whatever address a client declines). Every address of
    /// every pool has a declined row besides these.
    pub declined: usize,
}

/// The memory of a server, each part as long as [`Builder::layout`] says.
pub struct Arenas<M: Memory> {
    pub bindings: M::Bindings,
    pub offers: M::Offers,
    pub declined: M::Declined,
    pub places: M::Places,
    pub joined: M::Joined,
    pub pools: M::Pools,
    pub values: M::Values,
    pub parameters: M::Parameters,
    pub client_parameters: M::ClientParameters,
    pub class_parameters: M::ClassParameters,
    pub subnet_parameters: M::SubnetParameters,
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
    /// client identifier is longer than [`Builder::client_id_bytes`];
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

/// The server, from [`Server::builder`].
pub struct Server<M: Memory> {
    kept: Kept<M>,
    state: State<M>,
}

/// The settings, in the server's memory.
struct Kept<M: Memory> {
    pools: M::Pools,
    values: M::Values,
    parameters: M::Parameters,
    client_parameters: M::ClientParameters,
    class_parameters: M::ClassParameters,
    subnet_parameters: M::SubnetParameters,
    rules: Rules,
}

impl<M: Memory> Kept<M> {
    fn view(&self) -> Config<'_> {
        Config {
            pools: self.pools.as_ref(),
            values: self.values.as_ref(),
            explicit: self.parameters.as_ref(),
            clients: self.client_parameters.as_ref(),
            classes: self.class_parameters.as_ref(),
            subnets: self.subnet_parameters.as_ref(),
            rules: self.rules,
        }
    }
}

/// What changes from call to call. Hot fields first.
struct State<M: Memory> {
    now_ms: u64,
    bindings_len: usize,
    offers_len: usize,
    declined_len: usize,
    /// How many declined rows may hold addresses outside every pool.
    declined_outside_max: usize,
    /// The row of the first list head in `places`: the number of pool
    /// addresses.
    heads: usize,
    bindings: M::Bindings,
    offers: M::Offers,
    declined: M::Declined,
    places: M::Places,
    joined: M::Joined,
}

impl<M: Memory> Clone for Server<M>
where
    M::Bindings: Clone,
    M::Offers: Clone,
    M::Declined: Clone,
    M::Places: Clone,
    M::Joined: Clone,
    M::Pools: Clone,
    M::Values: Clone,
    M::Parameters: Clone,
    M::ClientParameters: Clone,
    M::ClassParameters: Clone,
    M::SubnetParameters: Clone,
{
    fn clone(&self) -> Self {
        let (kept, state) = (&self.kept, &self.state);
        Self {
            kept: Kept {
                pools: kept.pools.clone(),
                values: kept.values.clone(),
                parameters: kept.parameters.clone(),
                client_parameters: kept.client_parameters.clone(),
                class_parameters: kept.class_parameters.clone(),
                subnet_parameters: kept.subnet_parameters.clone(),
                rules: kept.rules,
            },
            state: State {
                now_ms: state.now_ms,
                bindings_len: state.bindings_len,
                offers_len: state.offers_len,
                declined_len: state.declined_len,
                declined_outside_max: state.declined_outside_max,
                heads: state.heads,
                bindings: state.bindings.clone(),
                offers: state.offers.clone(),
                declined: state.declined.clone(),
                places: state.places.clone(),
                joined: state.joined.clone(),
            },
        }
    }
}

impl<M: Memory> Server<M> {
    /// The clock, in milliseconds.
    pub const fn now_ms(&self) -> u64 {
        self.state.now_ms
    }

    /// The bindings, live and kept (RFC 2131 sections 3.1 and 4.3.4).
    pub fn bindings(&self) -> &[Binding] {
        &self.state.bindings.as_ref()[..self.state.bindings_len]
    }

    /// The held offers.
    pub fn offers(&self) -> &[Offer] {
        &self.state.offers.as_ref()[..self.state.offers_len]
    }

    /// The addresses marked not available.
    pub fn declined(&self) -> &[Declined] {
        &self.state.declined.as_ref()[..self.state.declined_len]
    }

    /// `ServerTickStep`: `elapsed_ms` have passed. Offers past their hold
    /// are let go; a declined address whose probation is over may be used
    /// again (RFC 2131 section 4.3.3). Bindings are kept: a lease past its
    /// expiry is no longer live, and is kept as the client's previous
    /// address (RFC 2131 section 4.3.1). `false`, with nothing changed,
    /// when the clock would pass [`LIMIT`].
    pub fn tick(&mut self, elapsed_ms: u64) -> bool {
        self.state.tick(self.kept.view(), elapsed_ms)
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
        self.state
            .receive(self.kept.view(), payload, interface, out)
    }
}

impl<M: Memory> State<M> {
    /// Takes on the rows an earlier server had stored, when this one could
    /// have written them (RFC 2131 section 3.3: the clock and the leases
    /// survive a restart).
    fn restore(
        &mut self,
        config: Config<'_>,
        bindings: &[Binding],
        declined: &[Declined],
    ) -> Result<(), BuildError> {
        fits(
            Table::Bindings,
            bindings.len(),
            self.bindings.as_ref().len(),
        )?;
        fits(
            Table::Declined,
            declined.len(),
            self.declined.as_ref().len(),
        )?;
        let now_s = self.now_s();
        table::bindings_sound(config, bindings, now_s)?;
        table::declined_sound(declined, now_s)?;
        let outside = table::outside_rows(declined, declined.len(), config.pools);
        fits(Table::Declined, outside, self.declined_outside_max)?;
        self.bindings.as_mut()[..bindings.len()].copy_from_slice(bindings);
        self.declined.as_mut()[..declined.len()].copy_from_slice(declined);
        self.bindings_len = bindings.len();
        self.declined_len = declined.len();
        self.build_places(config);
        Ok(())
    }

    fn tick(&mut self, config: Config<'_>, elapsed_ms: u64) -> bool {
        if elapsed_ms > LIMIT - self.now_ms {
            return false;
        }
        let before_s = self.now_ms / 1000;
        let now = self.now_ms + elapsed_ms;
        self.now_ms = now;
        self.unmark_expired(config, before_s, now / 1000);
        self.unmark_ended_offers(config, now);
        let held = self.offers_len;
        self.offers_len = table::drop_offers(self.offers.as_mut(), held, now);
        let probation = config.rules.decline_probation_s;
        self.unmark_probation_over(config, now / 1000, probation);
        let declined = self.declined_len;
        self.declined_len =
            table::drop_declined(self.declined.as_mut(), declined, now / 1000, probation);
        true
    }

    fn receive(
        &mut self,
        config: Config<'_>,
        payload: &[u8],
        interface: Ipv4Addr,
        out: &mut [u8],
    ) -> Outcome {
        if out.len() < REPLY_BYTES_MAX {
            return Outcome::Refused;
        }
        let request = match request::Request::read(payload, self.joined.as_mut()) {
            Some(r) => r,
            None => return Outcome::Refused,
        };
        let kind = request.kind;
        match kind {
            dhcp::MessageType::Discover => {
                self.discover(config, &request, interface.to_bits(), out)
            }
            dhcp::MessageType::Request => self.request(config, &request, interface.to_bits(), out),
            dhcp::MessageType::Decline => self.decline(config, &request, interface.to_bits()),
            dhcp::MessageType::Release => self.release(config, &request, interface.to_bits()),
            dhcp::MessageType::Inform => self.inform(config, &request, out),
            _ => Outcome::Silent,
        }
    }
}

/// Whether there is room for the stored rows.
fn fits(table: Table, rows: usize, room: usize) -> Result<(), BuildError> {
    if rows > room {
        return Err(BuildError::Restored { table, rows, room });
    }
    Ok(())
}
