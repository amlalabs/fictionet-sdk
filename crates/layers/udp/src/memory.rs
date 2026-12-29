//! The layer's memory: one type parameter, `M: Memory`, names every arena.
//!
//! The caller computes what a configuration needs with [`layout`], makes
//! each arena once, and hands them to [`Udp::new`](crate::Udp::new) as
//! [`Arenas`]. The layer allocates nothing after: the sockets (its ports)
//! and their two queues each live in the caller's memory for the layer's
//! whole life. A received datagram's data is copied once, into the receive
//! queue of its socket, because the socket keeps it; a datagram sent is
//! written straight into the caller's frame from the send queue.

use fictionet_core::layer::Rows;
use fictionet_core::sat_mul_usize;

use crate::{Bootstrap, Meta, Socket};

/// Every arena of the layer, named by one type.
pub trait Memory: Sized {
    /// A table arena: the entries of one queue, one per datagram it holds.
    type Meta: AsRef<[Meta]> + AsMut<[Meta]>;
    /// A byte arena: the octets of one queue's datagrams.
    type Payload: AsRef<[u8]> + AsMut<[u8]>;
    /// The sockets: a table arena of one row per receive port, each with
    /// its receive and send queues.
    type Rows: Rows<Socket<Self::Meta, Self::Payload>>;
    /// The host's addresses: [`Addresses`], held or borrowed.
    type Addresses: AddressList;
    /// The most a socket in this memory may hold of the permission to send
    /// from the unspecified address while the host acquires its address
    /// ([`Bootstrap`]): with `Off`, none may, [`Udp::permit_bootstrap`]
    /// refuses (`BootstrapRefusal::NotAcquiring`), and no datagram looks at its
    /// socket's permission.
    ///
    /// [`Udp::permit_bootstrap`]: crate::Udp::permit_bootstrap
    const BOOTSTRAP: Bootstrap;
}

/// How many addresses of each family the host holds that UDP may send
/// from: as many as IP holds by default.
pub const ADDRESSES: usize = 4;

/// Every address of the host, any of which a datagram may go from (RFC
/// 1122 section 3.3.4.2: "An application MUST be able to explicitly specify
/// the source address"); `0` marks an empty place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Addresses<V4 = [u32; ADDRESSES], V6 = [u128; ADDRESSES]> {
    /// The IPv4 addresses.
    pub v4: V4,
    /// The IPv6 addresses.
    pub v6: V6,
    /// Whether IP runs with `any_ip`: it then takes datagrams for, and
    /// sends from, unicast addresses it does not hold whose route points at
    /// one of its own, so UDP leaves a unicast source it does not find here
    /// to IP, which refuses one it does not take. `Udp::new` refuses it:
    /// the host the RFC describes holds every address it sends from (RFC
    /// 1122 section 3.2.1.3).
    pub any_ip: bool,
}

impl Addresses {
    /// A host with no addresses.
    pub const NONE: Self = Self {
        v4: [0; ADDRESSES],
        v6: [0; ADDRESSES],
        any_ip: false,
    };
}

/// The interface address tables as slices, with zero marking an unused place.
pub trait AddressList {
    /// The IPv4 addresses.
    fn ipv4(&self) -> &[u32];

    /// The IPv6 addresses.
    fn ipv6(&self) -> &[u128];

    /// Whether IP runs with `any_ip` ([`Addresses::any_ip`]).
    fn any_ip(&self) -> bool;
}

impl<V4: AsRef<[u32]>, V6: AsRef<[u128]>> AddressList for Addresses<V4, V6> {
    fn ipv4(&self) -> &[u32] {
        self.v4.as_ref()
    }

    fn ipv6(&self) -> &[u128] {
        self.v6.as_ref()
    }

    fn any_ip(&self) -> bool {
        self.any_ip
    }
}

impl<A: AddressList> AddressList for &A {
    fn ipv4(&self) -> &[u32] {
        (*self).ipv4()
    }

    fn ipv6(&self) -> &[u128] {
        (*self).ipv6()
    }

    fn any_ip(&self) -> bool {
        (*self).any_ip()
    }
}

/// The limits the user sets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
    /// How many sockets the layer holds at once.
    pub sockets: usize,
    /// How many datagrams each queue holds at once.
    pub entries: usize,
    /// The octets of each queue: the datagrams it holds together.
    pub payload_bytes: usize,
}

/// Host-level parameters of the UDP layer: the interface's local addresses,
/// first-hop `MMS_S` limits, and the key of its RFC 6056 ephemeral ports.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HostConfig {
    /// The interface's IPv4 source address (`0` when unconfigured, e.g. before
    /// `DHCPv4` completes).
    pub source4: u32,
    /// The interface's IPv6 source address (`0` when unconfigured).
    pub source6: u128,
    /// The largest IPv4 UDP datagram (header included) IP sends whole without
    /// fragmentation (`MMS_S`, RFC 1122 section 3.3.3).
    pub size4_max: usize,
    /// The largest IPv6 UDP datagram (header included) IP sends whole without
    /// fragmentation (`MMS_S`, RFC 1122 section 3.3.3).
    pub size6_max: usize,
    /// The key of the RFC 6056 ephemeral ports' keystream, from their own
    /// entropy source (`fictionet_core::UdpPortSource`), read by nothing
    /// else.
    pub ephemeral_key: [u8; 32],
}

impl HostConfig {
    /// An unconfigured host with no addresses or send limits yet.
    pub const ZERO: Self = Self {
        source4: 0,
        source6: 0,
        size4_max: 0,
        size6_max: 0,
        ephemeral_key: [0; 32],
    };
}

/// What a configuration needs: one count per arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    /// Places in the rows arena.
    pub rows: usize,
    /// Places in each queue's entries.
    pub entries: usize,
    /// Octets of each queue.
    pub payload_bytes: usize,
    /// Entries of every queue together (two queues a socket), for a
    /// caller that cuts them from one table.
    pub entries_total: usize,
    /// Octets of every queue together, for a caller that cuts them from
    /// one buffer.
    pub payload_total: usize,
}

/// What `config` needs. A total that does not fit a `usize` is
/// `usize::MAX`, which [`Udp::new`](crate::Udp::new) refuses.
#[must_use]
pub const fn layout(config: &Config) -> Layout {
    let queues = sat_mul_usize(2, config.sockets);
    Layout {
        rows: config.sockets,
        entries: config.entries,
        payload_bytes: config.payload_bytes,
        entries_total: sat_mul_usize(queues, config.entries),
        payload_total: sat_mul_usize(queues, config.payload_bytes),
    }
}

/// One value of each arena of `M`, handed to the layer once, when it is
/// made.
pub struct Arenas<M: Memory> {
    /// The sockets, each with its queues.
    pub rows: M::Rows,
    /// The host's addresses.
    pub addresses: M::Addresses,
}

/// Whether every place of `rows` below `count()` holds a socket whose queues
/// have the size `layout` says, no smaller and no larger, and bounded by
/// `usize::MAX / 2` so queue index arithmetic never overflows.
pub fn queues_fit<E, P, R>(rows: &R, layout: &Layout) -> bool
where
    E: AsRef<[Meta]> + AsMut<[Meta]>,
    P: AsRef<[u8]> + AsMut<[u8]>,
    R: Rows<Socket<E, P>>,
{
    let half = usize::MAX / 2;
    let count = rows.count();
    let mut at = 0;
    while at < count {
        let Some(row) = rows.row(at) else {
            return false;
        };
        let rx_m = row.rx.meta.as_ref().len();
        let tx_m = row.tx.meta.as_ref().len();
        let rx_p = row.rx.payload.as_ref().len();
        let tx_p = row.tx.payload.as_ref().len();
        if (rx_m != layout.entries) | (rx_m > half) {
            return false;
        }
        if (tx_m != layout.entries) | (tx_m > half) {
            return false;
        }
        if (rx_p != layout.payload_bytes) | (rx_p > half) {
            return false;
        }
        if (tx_p != layout.payload_bytes) | (tx_p > half) {
            return false;
        }
        at += 1;
    }
    true
}
