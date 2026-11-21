#![no_std]
//! The network between a world's hosts.
//!
//! Each host is attached at a port, on a link with its own delay and room.
//! The network takes whole IP packets from a port and reads only their
//! destination. The routes send each packet to a port, after the delay of
//! both links and of the window on the way, or the packet is dropped with
//! its reason: no destination could be read, no route, the far link was
//! full, or a window drops it. A window may also hold a packet until a later
//! window lets it go. Nothing else happens to a packet: every packet taken
//! is delivered, dropped, or held, and counted once.
//!
//! A packet waits in its destination link until the host there pulls it, so
//! a host that pulls nothing fills its link, and the link drops what it
//! cannot hold. That room is the only limit on what hosts send: a step takes
//! every packet the host sends and hands each dropped one back as a note in
//! the same step. The configuration comes from the world's own code and has
//! no limits. The counts and the clock are 64-bit; once `taken` is full the
//! network refuses input and leaves what it did not take with the host. The
//! network does not change, split, join or answer packets, and no packet
//! changes its routes. Each delivery carries the sending port and the
//! occurrence number assigned when the network took it.
//!
//! A world wires host `h` with `net.at(h)`: the network then takes what is
//! stepped into it as sent by `h`, and gives `h` what is due for it.
//!
//! The work for a packet grows neither with the packets held nor with the
//! configuration, beyond the logarithm of a heap or a search. A route is
//! found in one step per bit of the destination. The windows between two
//! ports are kept as one timeline, so what they do now is one search. Each
//! link keeps its due packets in a heap, earliest first. Packets a window
//! holds wait by pair of ports, and a pair is looked at again only when the
//! clock passes the next start or stop of one of its own windows; a pair
//! held on is not walked, and a pair let go or dropped empties at once. The
//! earliest due time of each link and the next start or stop of each pair
//! that holds packets are kept in heaps, so the wake is read, not searched.

#![allow(
    clippy::collapsible_if,
    clippy::manual_map,
    clippy::question_mark,
    clippy::vec_init_then_push,
    reason = "Written for Aeneas: one check per condition, no Option helpers or `?`, no `vec!`."
)]
// The lints whose fix Aeneas cannot translate (CONTRIBUTING.md, "Lints").
#![allow(
    clippy::option_if_let_else,
    reason = "Option::map_or and map_or_else are axioms in Aeneas's library"
)]
#![allow(
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    clippy::cast_sign_loss,
    reason = "the checked conversion, TryFrom between integers, is an axiom in Aeneas's library"
)]
#![allow(
    clippy::needless_bitwise_bool,
    reason = "with `&&` or `||` before an early return, Aeneas copies the rest of the \
              function once per operand; `&` and `|` keep one copy"
)]

extern crate alloc;

use crate::heap::{Before, Ranked};
use alloc::vec::Vec;
use fictionet_core::{Source, Time};

mod header;
mod heap;
mod lookup;
mod setup;
mod sorted;
mod timeline;

pub use setup::{Condition, Config, Link, Window};

use header::destination;

/// Why a packet was dropped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    /// The outer header held no destination.
    Malformed,
    /// No route covers the destination.
    Unrouted,
    /// The destination link held all it can.
    Full,
    /// A window dropped it.
    Condition,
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
    /// Drops for `Reason::Condition`.
    pub condition: u64,
}

impl Counts {
    const fn count(&mut self, reason: Reason) {
        match reason {
            Reason::Malformed => self.malformed += 1,
            Reason::Unrouted => self.unrouted += 1,
            Reason::Full => self.full += 1,
            Reason::Condition => self.condition += 1,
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
struct Due<P> {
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

/// A packet a window holds. `base` is when it is due by the delay of both
/// links.
struct Waiting<P> {
    packet: P,
    source: usize,
    ordinal: u64,
    base: u128,
}

/// One link's packets: the first `scheduled` rows of `rows` are its heap
/// of packets with a due time, and `held` counts those and the packets a
/// window holds for it.
struct Lane<P> {
    rows: Vec<Option<Due<P>>>,
    scheduled: usize,
    held: u64,
}

/// The packets a window holds between one pair of ports, in the order
/// taken, in the first `len` rows. While the pair's packets are being
/// dropped, those before row `next` are gone.
struct Hold<P> {
    rows: Vec<Option<Waiting<P>>>,
    len: usize,
    next: usize,
}

/// A pair whose held packets a window drops, by the place in the order
/// taken of the first of them still to drop.
struct Head {
    ordinal: u64,
    pair: usize,
}

impl Before for Head {
    fn before(&self, other: &Self) -> bool {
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
    /// Held in the link to `target` while a window of `pair` holds it;
    /// `base` is when it is due by the delay of both links, and `until` the
    /// next start or stop of a window of the pair.
    Held {
        target: usize,
        base: u128,
        pair: usize,
        until: Option<Time>,
    },
}

/// The network over a `Config`. Packets are any type that reads as a whole
/// IP packet.
pub struct Network<P> {
    config: Config,
    /// Each port's link.
    lanes: Vec<Lane<P>>,
    /// The due time of each link's first packet, by port.
    firsts: Ranked<u128>,
    /// The packets windows hold, by pair of ports.
    holds: Vec<Hold<P>>,
    /// For each pair that holds packets, the next start or stop of one of
    /// its windows: until then, what its windows do stays the same.
    edges: Ranked<u128>,
    /// The pairs a window drops in this step, in a heap by `Head` in the
    /// first `dropping` rows.
    drops_due: Vec<Option<Head>>,
    dropping: usize,
    /// The port the next step comes from and the next pull goes to.
    at: usize,
    now: Time,
    held: u64,
    taken: u64,
    delivered: u64,
    drops: Counts,
}

/// The later of a due time and now.
const fn later(due: u128, now: Time) -> u128 {
    let now = now.0 as u128;
    if due < now { now } else { due }
}

/// The earlier of `best` and `at`; `None` is never.
const fn sooner(best: Option<u128>, at: u128) -> Option<u128> {
    match best {
        Some(earlier) => {
            if earlier <= at {
                best
            } else {
                Some(at)
            }
        }
        None => Some(at),
    }
}

impl<P> Network<P> {
    /// A network with nothing in it, at time zero.
    #[must_use]
    pub fn new(config: Config) -> Self {
        let mut lanes = Vec::new();
        while lanes.len() < config.ports() {
            lanes.push(Lane {
                rows: Vec::new(),
                scheduled: 0,
                held: 0,
            });
        }
        let mut holds = Vec::new();
        while holds.len() < config.pairs() {
            holds.push(Hold {
                rows: Vec::new(),
                len: 0,
                next: 0,
            });
        }
        let firsts = Ranked::new(config.ports());
        let edges = Ranked::new(config.pairs());
        Self {
            config,
            lanes,
            firsts,
            holds,
            edges,
            drops_due: Vec::new(),
            dropping: 0,
            at: 0,
            now: Time(0),
            held: 0,
            taken: 0,
            delivered: 0,
            drops: Counts {
                malformed: 0,
                unrouted: 0,
                full: 0,
                condition: 0,
            },
        }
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
    pub const fn config(&self) -> &Config {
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

    /// Brings the network to `now`. Each pair of ports whose windows start
    /// or stop by then is looked at again: its held packets are held on,
    /// given their due time, or dropped. The dropped ones go to `notes` in
    /// the order taken.
    fn advance<F: FnMut(Dropped<P>)>(&mut self, now: Time, notes: &mut F) {
        if self.now.0 < now.0 {
            self.now = now;
        }
        self.settle();
        self.drop_marked(notes);
    }

    /// Looks again at each pair whose next window start or stop has come.
    fn settle(&mut self) {
        let now = u128::from(self.now.0);
        loop {
            let Some((pair, edge)) = self.edges.least() else {
                return;
            };
            if now < edge {
                return;
            }
            self.edges.clear(pair);
            self.reconsider(pair);
        }
    }

    /// What the windows of `pair` do now to the packets they hold: held
    /// on until the next start or stop, let go, or marked to drop.
    fn reconsider(&mut self, pair: usize) {
        let phase = self.config.phase(pair, self.now);
        match phase.effect {
            Condition::Hold => {
                if let Some(until) = phase.until {
                    self.edges.set(pair, u128::from(until.0));
                }
            }
            Condition::Open(extra) => self.release(pair, extra),
            Condition::Drop => {
                let ordinal = match &self.holds[pair].rows[0] {
                    Some(first) => first.ordinal,
                    None => return,
                };
                heap::push(&mut self.drops_due, self.dropping, Head { ordinal, pair });
                self.dropping += 1;
            }
        }
    }

    /// Lets go every packet `pair` holds. Each keeps its port and is due
    /// `extra` after the later of now and its time by the links.
    fn release(&mut self, pair: usize, extra: u64) {
        let target = self.config.target(pair);
        let mut at = 0;
        while at < self.holds[pair].len {
            if let Some(waiting) = self.holds[pair].rows[at].take() {
                let due = later(waiting.base, self.now) + u128::from(extra);
                self.schedule(
                    target,
                    Due {
                        packet: waiting.packet,
                        source: waiting.source,
                        ordinal: waiting.ordinal,
                        deadline: due,
                    },
                );
            }
            at += 1;
        }
        self.holds[pair].len = 0;
    }

    /// Drops the packets of the pairs marked to drop, in the order taken
    /// across all of them.
    fn drop_marked<F: FnMut(Dropped<P>)>(&mut self, notes: &mut F) {
        loop {
            let Some(head) = heap::pop(&mut self.drops_due, self.dropping) else {
                return;
            };
            self.dropping -= 1;
            let pair = head.pair;
            let at = self.holds[pair].next;
            let waiting = self.holds[pair].rows[at].take();
            let following = if at + 1 < self.holds[pair].len {
                match &self.holds[pair].rows[at + 1] {
                    Some(row) => Some(row.ordinal),
                    None => None,
                }
            } else {
                None
            };
            if let Some(ordinal) = following {
                self.holds[pair].next = at + 1;
                heap::push(&mut self.drops_due, self.dropping, Head { ordinal, pair });
                self.dropping += 1;
            } else {
                self.holds[pair].len = 0;
                self.holds[pair].next = 0;
            }
            if let Some(waiting) = waiting {
                let target = self.config.target(pair);
                self.lanes[target].held -= 1;
                self.held -= 1;
                self.drops.count(Reason::Condition);
                notes(Dropped {
                    packet: waiting.packet,
                    reason: Reason::Condition,
                });
            }
        }
    }

    /// Puts a packet with its due time into the heap of the link to
    /// `target`.
    fn schedule(&mut self, target: usize, row: Due<P>) {
        let lane = &mut self.lanes[target];
        heap::push(&mut lane.rows, lane.scheduled, row);
        lane.scheduled += 1;
        let first = match &lane.rows[0] {
            Some(first) => first.deadline,
            None => return,
        };
        self.firsts.set(target, first);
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
        let base = u128::from(self.now.0) + u128::from(near.delay) + u128::from(far.delay);
        let Some(pair) = self.config.pair(source, target) else {
            return self.room(target, far, Fate::Due { target, due: base });
        };
        let phase = self.config.phase(pair, self.now);
        match phase.effect {
            Condition::Drop => Fate::Drop(Reason::Condition),
            Condition::Open(extra) => self.room(
                target,
                far,
                Fate::Due {
                    target,
                    due: base + u128::from(extra),
                },
            ),
            Condition::Hold => self.room(
                target,
                far,
                Fate::Held {
                    target,
                    base,
                    pair,
                    until: phase.until,
                },
            ),
        }
    }

    /// `fate`, unless the link to `target` holds all it can.
    fn room(&self, target: usize, far: Link, fate: Fate) -> Fate {
        if far.holds as u64 <= self.lanes[target].held {
            return Fate::Drop(Reason::Full);
        }
        fate
    }

    /// Hands the host on `port` its earliest due packet, first taken among
    /// equals.
    fn deliver(&mut self, port: usize) -> Option<Delivery<P>> {
        if port >= self.lanes.len() {
            return None;
        }
        let now = u128::from(self.now.0);
        let lane = &mut self.lanes[port];
        if lane.scheduled == 0 {
            return None;
        }
        let due = match &lane.rows[0] {
            Some(first) => first.deadline,
            None => return None,
        };
        if now < due {
            return None;
        }
        let Some(row) = heap::pop(&mut lane.rows, lane.scheduled) else {
            return None;
        };
        lane.scheduled -= 1;
        lane.held -= 1;
        let first = if lane.scheduled == 0 {
            None
        } else {
            match &lane.rows[0] {
                Some(first) => Some(first.deadline),
                None => None,
            }
        };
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
    /// not pulled, else the earliest of the due times of the packets and
    /// the next start or stop of a window between the ports of a packet a
    /// window holds. That start or stop may change nothing, when an earlier
    /// window of the pair still decides, so a wake can come early, never
    /// late. `None` when no packet has a due time and no window of a pair
    /// with held packets starts or stops again. A due time can be later
    /// than the clock goes, so it is a `u128` on the clock's scale.
    fn wake(&self) -> Option<u128> {
        let due = match self.firsts.least() {
            Some((_, first)) => Some(later(first, self.now)),
            None => None,
        };
        match self.edges.least() {
            Some((_, edge)) => sooner(due, edge),
            None => due,
        }
    }
}

impl<P: AsRef<[u8]>> Network<P> {
    /// Brings the network to `now` and takes the packets in `inputs` as
    /// sent from the current port. Each packet dropped in the step goes to
    /// `notes` with its reason, in order: first those a window drops as the
    /// clock moves, in the order taken, then those taken now.
    ///
    /// Returns whether the port has a link, and the next time the network
    /// wants a step. What the network does not take stays in `inputs`: all
    /// of it at a port with no link, and everything once `taken` is full.
    pub fn step<I: Source<P>, F: FnMut(Dropped<P>)>(
        &mut self,
        now: Time,
        inputs: &mut I,
        notes: &mut F,
    ) -> (bool, Option<u128>) {
        self.advance(now, notes);
        let attached = self.config.attached(self.at);
        if attached {
            self.take(inputs, notes);
        }
        (attached, self.wake())
    }

    /// Takes the packets in `inputs` from the current port, while `taken`
    /// can count them.
    fn take<I: Source<P>, F: FnMut(Dropped<P>)>(&mut self, inputs: &mut I, notes: &mut F) {
        while self.taken < u64::MAX {
            match inputs.next() {
                Some(packet) => self.arrive(packet, notes),
                None => return,
            }
        }
    }

    /// Takes `packet` from the current port.
    fn arrive<F: FnMut(Dropped<P>)>(&mut self, packet: P, notes: &mut F) {
        let fate = self.fate(self.at, packet.as_ref());
        let ordinal = self.taken;
        self.taken += 1;
        match fate {
            Fate::Drop(reason) => {
                self.drops.count(reason);
                notes(Dropped { packet, reason });
            }
            Fate::Due { target, due } => {
                self.lanes[target].held += 1;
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
            Fate::Held {
                target,
                base,
                pair,
                until,
            } => {
                self.lanes[target].held += 1;
                self.held += 1;
                let hold = &mut self.holds[pair];
                let waiting = Waiting {
                    packet,
                    source: self.at,
                    ordinal,
                    base,
                };
                heap::place(&mut hold.rows, hold.len, waiting);
                hold.len += 1;
                if hold.len == 1 {
                    if let Some(until) = until {
                        self.edges.set(pair, u128::from(until.0));
                    }
                }
            }
        }
    }
}

/// The earliest due packet for the current port.
impl<P> Source<Delivery<P>> for Network<P> {
    fn next(&mut self) -> Option<Delivery<P>> {
        let port = self.at;
        self.deliver(port)
    }
}

#[cfg(test)]
mod tests;
