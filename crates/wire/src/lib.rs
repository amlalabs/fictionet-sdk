#![no_std]
//! A simulated network between hosts, with delays and full links.
//!
//! It is not a device for a network of `fictionet-net`: your program carries the
//! packets between the two. To try sockets in one program, that crate's
//! `phy::Loopback` is enough.
//!
//! Each host is attached at a port, on a link with its own delay and room.
//! The network takes whole IP packets from a port and reads only their
//! destination. The routes send each packet to a port, after the delay of
//! both links, or the packet is dropped with its reason: no destination
//! could be read, no route, or the far link was full. Nothing else happens
//! to a packet: every packet taken is delivered, dropped, or held, and
//! counted once. Loss, extra delay and partitions are not part of the
//! network: they are the caller's own filters and machines on the packets
//! where they apply.
//!
//! A packet waits in its destination link until the host there pulls it, so
//! a host that pulls nothing fills its link, and the link drops what it
//! cannot hold. That room is the only limit on what hosts send: a step takes
//! every packet the host sends and hands each dropped one back as a note in
//! the same step. The counts and the clock are 64-bit; once `taken` is full
//! the network refuses input and leaves what it did not take with the host.
//! The network does not change, split, join or answer packets, and no packet
//! changes its routes. Each delivery carries the sending port and the
//! occurrence number assigned when the network took it.
//!
//! The caller wires host `h` with `net.at(h)`: the network then takes what is
//! stepped into it as sent by `h`, and gives `h` what is due for it.
//!
//! Memory: the caller provides all of it, once, as [`Memory`]'s containers:
//! the configuration's in a [`Setup`], each link's packets and the wake
//! order's in [`Tables`]. [`Size`] computes how much a configuration needs.
//! Packets are moved, never copied: a packet is whatever handle the caller's
//! packet pool gives, read in place. Nothing allocates.
//!
//! The work for a packet grows neither with the packets held nor with the
//! number of hosts or links, beyond the logarithm of a heap. A route is
//! found in one step per bit of the destination. Each link keeps its due
//! packets in a heap, earliest first, in its own rows, and the earliest due
//! time of each link is kept in a heap too, so the wake is read, not
//! searched.
//!
//! `clone` copies the network with the packets it holds, where the
//! containers have `Clone`: the two then go on apart. A packet that is a
//! handle to a pool is copied as the handle, so copy the pool with it.

#[cfg(test)]
extern crate alloc;

use crate::heap::{Before, Ranked};
use fictionet_core::{Cidr, Time};

mod header;
mod heap;
mod lookup;
mod setup;

pub use lookup::Node;
pub use setup::{Config, Link, Setup, Size};

use header::destination;

/// The containers the network's memory comes in. Each associated type is
/// any container of rows: an array, a borrowed slice, or a boxed slice.
pub trait Memory {
    /// A packet: a handle from the world's packet pool, read in place.
    type Packet: AsRef<[u8]>;
    /// A link per port.
    type Links: AsRef<[Link]> + AsMut<[Link]>;
    /// Whether each port leads outside the world.
    type Gateways: AsRef<[bool]> + AsMut<[bool]>;
    /// The routes.
    type Routes: AsRef<[(Cidr, usize)]> + AsMut<[(Cidr, usize)]>;
    /// The nodes of one route tree.
    type Nodes: AsRef<[Node]> + AsMut<[Node]>;
    /// The packets in one link: as many rows as the link holds.
    type Rows: AsRef<[Option<Due<Self::Packet>>]> + AsMut<[Option<Due<Self::Packet>>]>;
    /// Each port's link and its rows.
    type Lanes: AsRef<[Lane<Self::Rows>]> + AsMut<[Lane<Self::Rows>]>;
    /// The ports with a packet in their link, in a heap by its due time.
    type Order: AsRef<[usize]> + AsMut<[usize]>;
    /// Each port's row in `Order`.
    type Places: AsRef<[Option<usize>]> + AsMut<[Option<usize>]>;
    /// Each port's earliest due time.
    type Times: AsRef<[Option<u128>]> + AsMut<[Option<u128>]>;
}

/// The memory the network keeps its packets and its wake order in, given
/// once to [`Network::new`], a row per port in each: each port's lane has
/// as many rows as its link holds.
#[derive(Debug)]
pub struct Tables<M: Memory> {
    /// Each port's link and its rows.
    pub lanes: M::Lanes,
    /// The ports with a packet in their link, by due time.
    pub order: M::Order,
    /// Each port's row in `order`.
    pub places: M::Places,
    /// Each port's earliest due time.
    pub times: M::Times,
}

/// Why a packet was dropped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    /// The outer header held no destination.
    Malformed,
    /// No route covers the destination.
    Unrouted,
    /// The destination link held all it can.
    Full,
}

/// A dropped packet and why.
#[derive(Debug, PartialEq, Eq)]
pub struct Dropped<P> {
    /// The packet, handed back.
    pub packet: P,
    /// Why it was dropped.
    pub reason: Reason,
}

/// Packets dropped, by reason.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    /// Drops for `Reason::Malformed`.
    pub malformed: u64,
    /// Drops for `Reason::Unrouted`.
    pub unrouted: u64,
    /// Drops for `Reason::Full`.
    pub full: u64,
}

impl Counts {
    const fn count(&mut self, reason: Reason) {
        match reason {
            Reason::Malformed => self.malformed += 1,
            Reason::Unrouted => self.unrouted += 1,
            Reason::Full => self.full += 1,
        }
    }
}

/// A received packet with its network-assigned origin and occurrence.
#[derive(Debug, PartialEq, Eq)]
pub struct Delivery<P> {
    /// The port the packet was sent from.
    pub source: usize,
    /// Its place in the order the network took packets, counting from 0.
    pub ordinal: u64,
    /// The packet, unchanged.
    pub packet: P,
}

/// A packet with its due time, in its destination link's heap. `ordinal`
/// is its place in the order the network took packets.
#[derive(Clone, Debug)]
pub struct Due<P> {
    packet: P,
    source: usize,
    ordinal: u64,
    deadline: u128,
}

/// Earliest due first, first taken among equals.
impl<P> Before for Due<P> {
    fn before(&self, other: &Self) -> bool {
        if self.deadline < other.deadline {
            return true;
        }
        if other.deadline < self.deadline {
            return false;
        }
        self.ordinal < other.ordinal
    }
}

/// Where one link keeps its packets: its rows, the first `scheduled` of
/// them a heap of its packets.
#[derive(Clone)]
pub struct Lane<R> {
    rows: R,
    scheduled: usize,
}

impl<R> Lane<R> {
    /// A link that keeps its packets in `rows`.
    pub const fn new(rows: R) -> Self {
        Self { rows, scheduled: 0 }
    }
}

/// What happens to a packet the network takes.
enum Fate {
    Drop(Reason),
    /// Held in the link to `target`, due at `due`.
    Due {
        target: usize,
        due: u128,
    },
}

/// The network over a `Config`. Packets are any type that reads as a whole
/// IP packet.
pub struct Network<M: Memory> {
    config: Config<M>,
    /// Each port's link and its packets.
    lanes: M::Lanes,
    /// The due time of each link's first packet, by port.
    firsts: Ranked<M::Order, M::Places, M::Times>,
    /// The port the next step comes from and the next pull goes to.
    at: usize,
    now: Time,
    held: u64,
    taken: u64,
    delivered: u64,
    drops: Counts,
}

/// Shows the counts, and none of the packets.
impl<M: Memory> core::fmt::Debug for Network<M> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Network")
            .field("config", &self.config)
            .field("held", &self.held)
            .field("taken", &self.taken)
            .field("delivered", &self.delivered)
            .finish_non_exhaustive()
    }
}

impl<M: Memory> Clone for Network<M>
where
    Config<M>: Clone,
    M::Lanes: Clone,
    M::Order: Clone,
    M::Places: Clone,
    M::Times: Clone,
{
    fn clone(&self) -> Self {
        Self {
            config: self.config.clone(),
            lanes: self.lanes.clone(),
            firsts: self.firsts.clone(),
            at: self.at,
            now: self.now,
            held: self.held,
            taken: self.taken,
            delivered: self.delivered,
            drops: self.drops,
        }
    }
}

/// The later of a due time and now.
const fn later(due: u128, now: Time) -> u128 {
    let now = now.0 as u128;
    if due < now { now } else { due }
}

/// Empties the rows of each attached port's lane; false when there are
/// fewer lanes than ports, or a lane has fewer rows than its link holds.
fn prepare<M: Memory>(config: &Config<M>, lanes: &mut [Lane<M::Rows>]) -> bool {
    let ports = config.ports();
    if lanes.len() < ports {
        return false;
    }
    let mut port = 0;
    while port < ports {
        let holds = match config.link(port) {
            Some(link) => link.holds,
            None => 0,
        };
        let lane = &mut lanes[port];
        lane.scheduled = 0;
        if !heap::vacate(lane.rows.as_mut(), holds) {
            return false;
        }
        port += 1;
    }
    true
}

/// The due time of the first packet in a link's rows.
const fn first_due<P>(rows: &[Option<Due<P>>]) -> Option<u128> {
    match &rows[0] {
        Some(first) => Some(first.deadline),
        None => None,
    }
}

impl<M: Memory> Network<M> {
    /// A network with nothing in it, at time zero, over the caller's
    /// memory, or `None` when the memory is too small for the
    /// configuration.
    pub fn new(config: Config<M>, memory: Tables<M>) -> Option<Self> {
        let mut lanes = memory.lanes;
        if !prepare(&config, lanes.as_mut()) {
            return None;
        }
        let Some(firsts) = Ranked::new(memory.order, memory.places, memory.times, config.ports())
        else {
            return None;
        };
        Some(Self {
            config,
            lanes,
            firsts,
            at: 0,
            now: Time(0),
            held: 0,
            taken: 0,
            delivered: 0,
            drops: Counts {
                malformed: 0,
                unrouted: 0,
                full: 0,
            },
        })
    }

    /// The network as seen from `port`: what is stepped in next is sent by
    /// that host, and what is pulled next is for it. A port with no link
    /// sends and gets nothing.
    pub const fn at(&mut self, port: usize) -> &mut Self {
        self.at = port;
        self
    }

    /// The configuration the network was made from.
    #[must_use]
    pub const fn config(&self) -> &Config<M> {
        &self.config
    }

    /// The network's time: the latest a step has brought it to.
    #[must_use]
    pub const fn now(&self) -> Time {
        self.now
    }

    /// Every packet the network has taken. At `u64::MAX` it takes no more.
    #[must_use]
    pub const fn taken(&self) -> u64 {
        self.taken
    }

    /// Every packet a host has pulled.
    #[must_use]
    pub const fn delivered(&self) -> u64 {
        self.delivered
    }

    /// Every packet dropped, by reason.
    #[must_use]
    pub const fn drops(&self) -> Counts {
        self.drops
    }

    /// The packets in links now. Taken is delivered plus dropped plus held.
    #[must_use]
    pub const fn held(&self) -> u64 {
        self.held
    }

    /// Puts a packet with its due time into the heap of the link to
    /// `target`.
    fn schedule(&mut self, target: usize, row: Due<M::Packet>) {
        let lanes: &mut [Lane<M::Rows>] = self.lanes.as_mut();
        let lane = &mut lanes[target];
        let scheduled = lane.scheduled;
        let rows: &mut [Option<Due<M::Packet>>] = lane.rows.as_mut();
        heap::push(rows, scheduled, row);
        let first = first_due(rows);
        lane.scheduled = scheduled + 1;
        if let Some(first) = first {
            self.firsts.set(target, first);
        }
    }

    /// What happens now to `bytes` sent from `source`.
    fn fate(&self, source: usize, bytes: &[u8]) -> Fate {
        let Some(wanted) = destination(bytes) else {
            return Fate::Drop(Reason::Malformed);
        };
        let Some(target) = self.config.port_for(wanted) else {
            return Fate::Drop(Reason::Unrouted);
        };
        let Some(near) = self.config.link(source) else {
            return Fate::Drop(Reason::Unrouted);
        };
        let Some(far) = self.config.link(target) else {
            return Fate::Drop(Reason::Unrouted);
        };
        let lanes: &[Lane<M::Rows>] = self.lanes.as_ref();
        if far.holds <= lanes[target].scheduled {
            return Fate::Drop(Reason::Full);
        }
        let due = u128::from(self.now.0) + u128::from(near.delay) + u128::from(far.delay);
        Fate::Due { target, due }
    }

    /// Hands the host on `port` its earliest due packet, first taken among
    /// equals.
    fn deliver(&mut self, port: usize) -> Option<Delivery<M::Packet>> {
        if port >= self.config.ports() {
            return None;
        }
        let now = u128::from(self.now.0);
        let lanes: &mut [Lane<M::Rows>] = self.lanes.as_mut();
        let lane = &mut lanes[port];
        let scheduled = lane.scheduled;
        if scheduled == 0 {
            return None;
        }
        let rows: &mut [Option<Due<M::Packet>>] = lane.rows.as_mut();
        let Some(due) = first_due(rows) else {
            return None;
        };
        if now < due {
            return None;
        }
        let Some(row) = heap::pop(rows, scheduled) else {
            return None;
        };
        let first = if scheduled == 1 {
            None
        } else {
            first_due(rows)
        };
        lane.scheduled = scheduled - 1;
        match first {
            Some(due) => self.firsts.set(port, due),
            None => self.firsts.clear(port),
        }
        self.held -= 1;
        self.delivered += 1;
        Some(Delivery {
            packet: row.packet,
            source: row.source,
            ordinal: row.ordinal,
        })
    }

    /// The next time the network wants a step: now if a packet is due and
    /// not pulled, else the earliest of the due times of the packets.
    /// `None` when no packet is held. A due time can be later than the
    /// clock goes, so it is a `u128` on the clock's scale.
    fn wake(&self) -> Option<u128> {
        match self.firsts.least() {
            Some((_, first)) => Some(later(first, self.now)),
            None => None,
        }
    }

    /// Brings the network to `now` and takes the packets in `inputs` as
    /// sent from the current port. Each packet dropped in the step goes to
    /// `notes` with its reason, in the order taken.
    ///
    /// Returns whether the port has a link, and the next time the network
    /// wants a step. What the network does not take stays in `inputs`: all
    /// of it at a port with no link, and everything once `taken` is full.
    pub fn step<I: Iterator<Item = M::Packet>, F: FnMut(Dropped<M::Packet>)>(
        &mut self,
        now: Time,
        inputs: &mut I,
        notes: &mut F,
    ) -> (bool, Option<u128>) {
        if self.now.0 < now.0 {
            self.now = now;
        }
        let attached = self.config.attached(self.at);
        if attached {
            self.take(inputs, notes);
        }
        (attached, self.wake())
    }

    /// The earliest due packet for the current port, first taken among
    /// equals.
    pub fn delivery(&mut self) -> Option<Delivery<M::Packet>> {
        let port = self.at;
        self.deliver(port)
    }

    /// Takes the packets in `inputs` from the current port, while `taken`
    /// can count them.
    fn take<I: Iterator<Item = M::Packet>, F: FnMut(Dropped<M::Packet>)>(
        &mut self,
        inputs: &mut I,
        notes: &mut F,
    ) {
        while self.taken < u64::MAX {
            match inputs.next() {
                Some(packet) => self.arrive(packet, notes),
                None => return,
            }
        }
    }

    /// Takes `packet` from the current port.
    fn arrive<F: FnMut(Dropped<M::Packet>)>(&mut self, packet: M::Packet, notes: &mut F) {
        let fate = self.fate(self.at, packet.as_ref());
        let ordinal = self.taken;
        self.taken += 1;
        match fate {
            Fate::Drop(reason) => {
                self.drops.count(reason);
                notes(Dropped { packet, reason });
            }
            Fate::Due { target, due } => {
                self.held += 1;
                self.schedule(
                    target,
                    Due {
                        packet,
                        source: self.at,
                        ordinal,
                        deadline: due,
                    },
                );
            }
        }
    }
}

#[cfg(test)]
mod tests;
