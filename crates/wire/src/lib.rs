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
//! use fictionet_wire::{
//!     Config, Due, Lane, Link, Memory, Network, Node, Reason, Setup, Size, Tables,
//! };
//! use std::iter::empty;
//!
//! fn main() -> Result<(), Box<dyn std::error::Error>> {
//!     let links = [Link { delay: 5, holds: 8 }, Link { delay: 7, holds: 2 }];
//!     let mut network = network(&links).ok_or("too little memory")?;
//!     let mut now = Time(0);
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
//!         for host in 0..links.len() {
//!             // From here on, the calls are for this host.
//!             network.at(host).step(now, &mut empty(), &mut |_| {});
//!             while let Some(delivery) = network.delivery() {
//!                 arrived.push((now.0, delivery.source, host));
//!                 // An answer would go out here, with `step`.
//!             }
//!         }
//!         // Every host has taken its packets. When does the next one arrive?
//!         let (_, next) = network.step(now, &mut empty(), &mut |_| {});
//!         match next {
//!             Some(time) => now = Time(u64::try_from(time)?),
//!             None => break,
//!         }
//!     }
//!     // Two packets from host 0 to host 1, after both delays: 5 + 7.
//!     assert_eq!(arrived, [(12, 0, 1), (12, 0, 1)]);
//!     Ok(())
//! }
//!
//! /// A network with one host on each link. Host `n` has the address 10.0.0.`n + 1`.
//! fn network(links: &[Link]) -> Option<Network<Vecs>> {
//!     let hosts = links.len();
//!     let size = Size::of(hosts, hosts, 0)?; // one IPv4 route for each host
//!     let mut config = Config::new(Setup {
//!         links: vec![Link { delay: 0, holds: 0 }; size.ports],
//!         gateways: vec![false; size.ports],
//!         routes: vec![(Cidr::ANY_V4, 0); size.routes],
//!         v4: vec![Node::LEAF; size.v4_nodes],
//!         v6: vec![Node::LEAF; size.v6_nodes],
//!     })?;
//!     for (n, link) in links.iter().enumerate() {
//!         let port = config.attach(*link)?;
//!         let address = Address::V4([10, 0, 0, n as u8 + 1]);
//!         if !config.route(Cidr::new(address, 32).ok()?, port) {
//!             return None;
//!         }
//!     }
//!     let lane = |link: &Link| Lane::new((0..link.holds).map(|_| None).collect());
//!     let tables = Tables {
//!         lanes: links.iter().map(lane).collect(),
//!         order: vec![0; size.ports],
//!         places: vec![None; size.ports],
//!         times: vec![None; size.ports],
//!     };
//!     Network::new(config, tables)
//! }
//!
//! /// The network's memory: a `Vec` for each part.
//! #[derive(Clone)]
//! struct Vecs;
//!
//! impl Memory for Vecs {
//!     type Packet = Vec<u8>;
//!     type Links = Vec<Link>;
//!     type Gateways = Vec<bool>;
//!     type Routes = Vec<(Cidr, usize)>;
//!     type Nodes = Vec<Node>;
//!     type Rows = Vec<Option<Due<Vec<u8>>>>;
//!     type Lanes = Vec<Lane<Self::Rows>>;
//!     type Order = Vec<usize>;
//!     type Places = Vec<Option<usize>>;
//!     type Times = Vec<Option<u128>>;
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
//! - **Ports.** Each host is at a port, a number from 0 in the order you
//!   [`attach`](Config::attach) the links. It has nothing to do with TCP and UDP ports.
//! - **Routes.** A [`route`](Config::route) says which port has an address. A prefix length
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
//!   of your choice, which [`Memory`] names. [`Size`] tells how much is needed.
//!
//! The network never changes a packet. It keeps the handle you give it, so a packet can be
//! a `Vec<u8>` or an index into a store of your own.
//!
//! # Copies
//!
//! `clone` copies the network with the packets in it. Your [`Memory`] type and its containers
//! must be `Clone` for that, as in the program above. The two then go on apart. If your packets are handles to a store, copy the store too.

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

/// Names the containers that hold the network's memory: arrays, slices or `Vec`s.
///
/// Implement it on an empty type of your own. The [front page](crate) has it with a `Vec` for
/// each, ready to copy.
pub trait Memory {
    /// A packet: anything that reads as the bytes of a whole IP packet.
    type Packet: AsRef<[u8]>;
    /// The link of each port.
    type Links: AsRef<[Link]> + AsMut<[Link]>;
    /// For each port, whether it is marked as a gateway.
    type Gateways: AsRef<[bool]> + AsMut<[bool]>;
    /// The routes.
    type Routes: AsRef<[(Cidr, usize)]> + AsMut<[(Cidr, usize)]>;
    /// A tree in which routes are looked up.
    type Nodes: AsRef<[Node]> + AsMut<[Node]>;
    /// The packets on one link: as many places as the link holds.
    type Rows: AsRef<[Option<Due<Self::Packet>>]> + AsMut<[Option<Due<Self::Packet>>]>;
    /// For each port, the packets on its link.
    type Lanes: AsRef<[Lane<Self::Rows>]> + AsMut<[Lane<Self::Rows>]>;
    /// The ports that have a packet on their link, in the order of arrival.
    type Order: AsRef<[usize]> + AsMut<[usize]>;
    /// For each port, its place in `Order`.
    type Places: AsRef<[Option<usize>]> + AsMut<[Option<usize>]>;
    /// For each port, when its next packet arrives.
    type Times: AsRef<[Option<u128>]> + AsMut<[Option<u128>]>;
}

/// The memory for the packets on their way, for [`Network::new`]. Each table has a place for
/// each port, and each lane as many places as the link of its port holds.
#[derive(Debug)]
pub struct Tables<M: Memory> {
    /// The packets on each link.
    pub lanes: M::Lanes,
    /// The ports with a packet on their link. Fill it with anything.
    pub order: M::Order,
    /// The place of each port in `order`. Fill it with anything.
    pub places: M::Places,
    /// When the next packet arrives at each port. Fill it with anything.
    pub times: M::Times,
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

/// The places for the packets on one link, for [`Tables::lanes`].
#[derive(Clone)]
pub struct Lane<R> {
    rows: R,
    scheduled: usize,
}

impl<R> Lane<R> {
    /// A link with nothing on it. `rows` has as many places as the link holds.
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

/// A simulated network of hosts. The [front page](crate) has a whole program.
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
    /// Makes a network with no packets in it, at time 0. `None` when `memory` has too few places for
    /// `config`: see [`Tables`].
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

    /// Chooses the host for the calls of [`step`](Self::step) and [`delivery`](Self::delivery) that follow,
    /// by its port, until you choose another. A port with no link sends nothing and gets nothing.
    pub const fn at(&mut self, port: usize) -> &mut Self {
        self.at = port;
        self
    }

    /// The configuration the network was made from.
    #[must_use]
    pub const fn config(&self) -> &Config<M> {
        &self.config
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
        if self.now.0 < now.0 {
            self.now = now;
        }
        let attached = self.config.attached(self.at);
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
