#![no_std]
//! A simulated network between the hosts of one program: each on a link with a delay
//! and limited room, so you can see how they behave when packets are late or lost.
//!
//! You give a [`Network`] the IP packets that a host sends. It finds the host each is for,
//! keeps it for the delay of both links, and then hands it over. A packet that does not
//! fit on a full link is dropped, and you hear of it. Time is a number you pass in, so
//! an hour of simulated time takes no longer than its packets.
//!
//! The packets are your own: this crate has no sockets. It does not plug into a
//! `fictionet-net` network either; to join the two, your program carries the packets
//! between them.
//!
//! If you depend on the one crate `fictionet` instead, write `fictionet::wire` for
//! `fictionet_wire` and `fictionet` for `fictionet_core`. That crate can also write the headers
//! of your packets: `write` in `fictionet::protocols::ip::ipv4` and in `ipv6`.
//!
//! # A first program
//!
//! Two hosts, 10.0.0.1 and 10.0.0.2. The first sends three packets at once, and the
//! second has room for two. The loop goes from one arrival straight to the next.
//!
//! ```
//! use fictionet_core::{Address, Cidr, Time};
//! use fictionet_wire::{Due, Link, Memory, Network, Node, Reason, Setup, Size};
//! use std::iter::empty;
//!
//! fn main() -> Result<(), Box<dyn std::error::Error>> {
//!     let mut network = network()?;
//!     let mut now = Time::ZERO;
//!
//!     // Host 0 sends three packets to host 1.
//!     let mut packets = vec![packet(1, 2), packet(1, 2), packet(1, 2)].into_iter();
//!     let mut lost = Vec::new();
//!     network
//!         .at(0)
//!         .step(now, &mut packets, &mut |dropped| lost.push(dropped.reason));
//!     assert_eq!(lost, [Reason::Full]);
//!
//!     let mut arrived = Vec::new();
//!     loop {
//!         for host in 0..network.links().len() {
//!             // From here on, the calls are for this host.
//!             network.at(host).step(now, &mut empty(), &mut |_| {});
//!             while let Some(delivery) = network.delivery() {
//!                 arrived.push((now.as_micros(), delivery.source, host));
//!                 // An answer would go out here, with `step`.
//!             }
//!         }
//!         // Every host has taken its packets. When does the next one arrive?
//!         let (_, next) = network.step(now, &mut empty(), &mut |_| {});
//!         match next {
//!             Some(time) => now = Time::from_micros(u64::try_from(time)?),
//!             None => break,
//!         }
//!     }
//!     // Two packets from host 0 to host 1, after both delays: 5 + 7.
//!     assert_eq!(arrived, [(12, 0, 1), (12, 0, 1)]);
//!     Ok(())
//! }
//!
//! /// Host 0 is 10.0.0.1, and host 1 is 10.0.0.2.
//! fn network() -> Result<Network<Vecs>, Box<dyn std::error::Error>> {
//!     let link = |delay, room| Link::new(delay, (0..room).map(|_| None).collect());
//!     let host = |last| Cidr::new(Address::V4([10, 0, 0, last]), 32);
//!     let routes = vec![(host(1)?, 0), (host(2)?, 1)];
//!     let size = Size::of(&routes).ok_or("too many routes")?;
//!     Ok(Network::new(Setup {
//!         links: vec![link(5, 8), link(7, 2)],
//!         routes,
//!         v4: vec![Node::LEAF; size.v4_nodes],
//!         v6: vec![Node::LEAF; size.v6_nodes],
//!     })?)
//! }
//!
//! /// The network's memory: a `Vec` for each part.
//! struct Vecs;
//!
//! impl Memory for Vecs {
//!     type Packet = Vec<u8>;
//!     type Rows = Vec<Option<Due<Vec<u8>>>>;
//!     type Links = Vec<Link<Self::Rows>>;
//!     type Routes = Vec<(Cidr, usize)>;
//!     type V4Nodes = Vec<Node>;
//!     type V6Nodes = Vec<Node>;
//! }
//!
//! /// An IPv4 packet with nothing in it.
//! fn packet(from: u8, to: u8) -> Vec<u8> {
//!     let mut packet = vec![0; 20];
//!     packet[0] = 0x45; // IPv4, with a header of 20 bytes
//!     packet[3] = 20; // the length of the packet
//!     packet[12..16].copy_from_slice(&[10, 0, 0, from]);
//!     packet[16..20].copy_from_slice(&[10, 0, 0, to]);
//!     packet
//! }
//! ```
//!
//! # How it works
//!
//! - **Ports.** Each host is at a port, a number from 0: the place of its link in
//!   [`Setup::links`]. It has nothing to do with TCP and UDP ports.
//! - **Routes.** [`Setup::routes`] says which port has an address. A prefix length
//!   of 32 means one IPv4 address, 128 one IPv6 address. A host can have several.
//! - **One host at a time.** [`at`](Network::at) says which host the next calls are for.
//!   [`step`](Network::step) then takes what that host sends and moves the time on, and
//!   [`delivery`](Network::delivery) gives what has arrived for it.
//! - **Time.** It has any unit you like, the same for delays and [`Time`]. `step` returns
//!   the time when the next packet arrives, so a program can go straight there.
//! - **Room.** A packet takes up room on the link of the host it is for, from when it is
//!   sent until that host takes it. So a host that takes nothing fills its link.
//! - **Speed.** A link has none: it delays all packets by the same time, however many there
//!   are. For a host that is slow, take its packets one by one, at the speed you want. The
//!   others wait on its link.
//! - **Loss and changes.** The network drops a packet only when no route leads to its
//!   destination, when it is not an IP packet, or when the link of the host it is for is
//!   full. To lose, delay or change others, do it in your program before `step`.
//! - **Memory.** The network allocates nothing. You hand it all of it once, in containers
//!   of your choice, which [`Memory`] names: slices you borrow, arrays, or `Vec`s on a heap
//!   that may refuse. You choose the room of each link, and [`Size`] tells how much looking
//!   up your routes needs.
//!
//! The network never changes a packet. It keeps the handle you give it, so a packet can be
//! a `Vec<u8>` or an index into a store of your own.
//!
//! # Copies
//!
//! `clone` copies the network with the packets in it, if the containers are `Clone`, as in
//! the program above. The two then go on apart. If your packets are handles to a store, copy
//! the store too.

#[cfg(test)]
extern crate alloc;

use crate::heap::Before;
use crate::lookup::Routing;
use crate::rank::Rank;
use fictionet_core::{Address, Cidr, Time};

mod header;
mod heap;
mod lookup;
mod rank;
mod setup;

pub use lookup::Node;
pub use setup::{Link, Setup, SetupError, Size};

use header::destination;

/// Names the containers that hold the network's memory: arrays, slices or `Vec`s.
///
/// Implement it on an empty type of your own. The [front page](crate) has it with a `Vec` for
/// each, ready to copy.
pub trait Memory {
    /// A packet: anything that reads as the bytes of a whole IP packet.
    type Packet: AsRef<[u8]>;
    /// The packets on one link: as many places as the link is to hold.
    type Rows: AsRef<[Option<Due<Self::Packet>>]> + AsMut<[Option<Due<Self::Packet>>]>;
    /// The link of each port.
    type Links: AsRef<[Link<Self::Rows>]> + AsMut<[Link<Self::Rows>]>;
    /// The routes, each a prefix and the port that has its addresses. The network only reads
    /// them, so a `&'static` slice will do.
    type Routes: AsRef<[(Cidr, usize)]>;
    /// The tree in which IPv4 routes are looked up.
    type V4Nodes: AsRef<[Node]> + AsMut<[Node]>;
    /// The tree in which IPv6 routes are looked up.
    type V6Nodes: AsRef<[Node]> + AsMut<[Node]>;
}

/// Why a packet was dropped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    /// It is not a whole IP packet: its version is neither 4 nor 6, or the lengths in its header
    /// don't match it. Nothing else is checked, not even the checksum.
    Malformed,
    /// No route leads to its destination.
    Unrouted,
    /// The link of the host it is for is full.
    Full,
}

/// A packet that the network dropped, as [`Network::step`] reports it.
#[derive(Debug, PartialEq, Eq)]
pub struct Dropped<P> {
    /// The packet, back from the network.
    pub packet: P,
    /// Why it was dropped.
    pub reason: Reason,
}

/// How many packets the network has dropped, for each [`Reason`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    /// Those that are not a whole IP packet: [`Reason::Malformed`].
    pub malformed: u64,
    /// Those with no route to their destination.
    pub unrouted: u64,
    /// Those for a full link.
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

/// A packet that has arrived, from [`Network::delivery`].
#[derive(Debug, PartialEq, Eq)]
pub struct Delivery<P> {
    /// The port of the host that sent it.
    pub source: usize,
    /// Its number among all packets the network has taken, from 0. Dropped ones count too.
    pub ordinal: u64,
    /// The packet, unchanged.
    pub packet: P,
}

/// A packet on its way. You name this type in [`Memory::Rows`] and never make one.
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

/// What happens to a packet the network takes.
enum Fate {
    Drop(Reason),
    /// Held in the link to `target`, due at `due`.
    Due {
        target: usize,
        due: u128,
    },
}

/// A simulated network of hosts. The [front page](crate) has a whole program.
pub struct Network<M: Memory> {
    links: M::Links,
    /// How many links have a packet on them: the rows of the heap in their ranks.
    ranked: usize,
    routing: Routing<M::Routes, M::V4Nodes, M::V6Nodes>,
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
            .field("links", &self.links())
            .field("held", &self.held)
            .field("taken", &self.taken)
            .field("delivered", &self.delivered)
            .finish_non_exhaustive()
    }
}

impl<M: Memory> Clone for Network<M>
where
    M::Links: Clone,
    M::Routes: Clone,
    M::V4Nodes: Clone,
    M::V6Nodes: Clone,
{
    fn clone(&self) -> Self {
        Self {
            links: self.links.clone(),
            ranked: self.ranked,
            routing: self.routing.clone(),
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
    let now = now.as_micros() as u128;
    if due < now { now } else { due }
}

/// Takes every packet off every link.
fn empty<P, R: AsMut<[Option<Due<P>>]>>(links: &mut [Link<R>]) {
    let mut port = 0;
    while port < links.len() {
        let link = &mut links[port];
        heap::vacate(link.rows.as_mut());
        link.scheduled = 0;
        link.rank = Rank::NONE;
        port += 1;
    }
}

/// The due time of the first packet in a link's rows.
const fn first_due<P>(rows: &[Option<Due<P>>]) -> Option<u128> {
    match &rows[0] {
        Some(first) => Some(first.deadline),
        None => None,
    }
}

impl<M: Memory> Network<M> {
    /// Makes a network with no packets in it, at time 0. Its memory can have been in use before:
    /// what is still in the rows and nodes goes.
    ///
    /// # Errors
    ///
    /// The first route that leads nowhere or that the nodes have no room for: see [`SetupError`].
    pub fn new(parts: Setup<M>) -> Result<Self, SetupError> {
        let mut links = parts.links;
        empty(links.as_mut());
        match Routing::new(parts.routes, parts.v4, parts.v6, links.as_ref().len()) {
            Ok(routing) => Ok(Self {
                links,
                ranked: 0,
                routing,
                at: 0,
                now: Time::ZERO,
                held: 0,
                taken: 0,
                delivered: 0,
                drops: Counts {
                    malformed: 0,
                    unrouted: 0,
                    full: 0,
                },
            }),
            Err(error) => Err(error),
        }
    }

    /// Chooses the host for the calls of [`step`](Self::step) and [`delivery`](Self::delivery) that follow,
    /// by its port, until you choose another. A port with no link sends nothing and gets nothing.
    pub const fn at(&mut self, port: usize) -> &mut Self {
        self.at = port;
        self
    }

    /// The link of each port.
    #[must_use]
    pub fn links(&self) -> &[Link<M::Rows>] {
        self.links.as_ref()
    }

    /// The routes it was made with.
    #[must_use]
    pub fn routes(&self) -> &[(Cidr, usize)] {
        self.routing.routes()
    }

    /// The port that packets for this address go to, or `None` without a route.
    #[must_use]
    pub fn port_for(&self, wanted: Address) -> Option<usize> {
        self.routing.port_for(wanted)
    }

    /// The latest time that a [`step`](Self::step) has given.
    #[must_use]
    pub const fn now(&self) -> Time {
        self.now
    }

    /// How many packets the network has taken from hosts, the dropped ones included.
    #[must_use]
    pub const fn taken(&self) -> u64 {
        self.taken
    }

    /// How many packets it has given to hosts.
    #[must_use]
    pub const fn delivered(&self) -> u64 {
        self.delivered
    }

    /// How many packets it has dropped, for each reason.
    #[must_use]
    pub const fn drops(&self) -> Counts {
        self.drops
    }

    /// How many packets are on links now. Each packet taken is either here, delivered or dropped.
    #[must_use]
    pub const fn held(&self) -> u64 {
        self.held
    }

    /// Puts a packet with its due time into the heap of the link to
    /// `target`.
    fn schedule(&mut self, target: usize, row: Due<M::Packet>) {
        let links: &mut [Link<M::Rows>] = self.links.as_mut();
        let link = &mut links[target];
        let scheduled = link.scheduled;
        let rows: &mut [Option<Due<M::Packet>>] = link.rows.as_mut();
        heap::push(rows, scheduled, row);
        let first = first_due(rows);
        link.scheduled = scheduled + 1;
        if let Some(first) = first {
            self.ranked = rank::set(links, self.ranked, target, first);
        }
    }

    /// What happens now to `bytes` sent from the port `source`, which has a link.
    fn fate(&self, source: usize, bytes: &[u8]) -> Fate {
        let Some(wanted) = destination(bytes) else {
            return Fate::Drop(Reason::Malformed);
        };
        let Some(target) = self.port_for(wanted) else {
            return Fate::Drop(Reason::Unrouted);
        };
        let links = self.links();
        let near = &links[source];
        let far = &links[target];
        if far.rows.as_ref().len() <= far.scheduled {
            return Fate::Drop(Reason::Full);
        }
        let due = u128::from(self.now.as_micros()) + u128::from(near.delay) + u128::from(far.delay);
        Fate::Due { target, due }
    }

    /// Hands the host on `port` its earliest due packet, first taken among
    /// equals.
    fn deliver(&mut self, port: usize) -> Option<Delivery<M::Packet>> {
        let now = u128::from(self.now.as_micros());
        let links: &mut [Link<M::Rows>] = self.links.as_mut();
        if port >= links.len() {
            return None;
        }
        let link = &mut links[port];
        let scheduled = link.scheduled;
        if scheduled == 0 {
            return None;
        }
        let rows: &mut [Option<Due<M::Packet>>] = link.rows.as_mut();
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
        link.scheduled = scheduled - 1;
        self.ranked = match first {
            Some(due) => rank::set(links, self.ranked, port, due),
            None => rank::clear(links, self.ranked, port),
        };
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
        match rank::least(self.links(), self.ranked) {
            Some((_, first)) => Some(later(first, self.now)),
            None => None,
        }
    }

    /// Moves the time of the whole network on to `now`, and sends the packets in `inputs` from the
    /// current host.
    ///
    /// It returns two things: whether the current port has a link, and when to call `step` again.
    /// That is the time when the next packet arrives for any host, `now` if one is waiting to be
    /// taken, and `None` if no packet is on its way. So take all [`delivery`](Self::delivery)s
    /// first, then ask with an empty `inputs`. Take and drop them also for a host that you have
    /// switched off: otherwise the answer stays `now`, and your time stands still. If a slow host
    /// leaves packets on its link on purpose, keep the times of what comes next yourself.
    ///
    /// The time is a `u128` because the delays can add up to more than the clock can show. Such a
    /// packet never arrives.
    ///
    /// Each packet it drops goes to `notes`, with the reason. With a `now` before the
    /// last one, the time stays at the last one.
    ///
    /// The network leaves in `inputs` what it does not take. That is everything at a port with no
    /// link, and everything once it has taken `u64::MAX` packets.
    pub fn step<I: Iterator<Item = M::Packet>, F: FnMut(Dropped<M::Packet>)>(
        &mut self,
        now: Time,
        inputs: &mut I,
        notes: &mut F,
    ) -> (bool, Option<u128>) {
        if self.now.as_micros() < now.as_micros() {
            self.now = now;
        }
        let attached = self.at < self.links().len();
        if attached {
            self.take(inputs, notes);
        }
        (attached, self.wake())
    }

    /// The next packet that has arrived for the current host, or `None`. The earliest comes first,
    /// and of those that arrived at the same time, the one that was sent first.
    ///
    /// Call it until it gives `None`: a packet takes up room on the link until you take it.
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
