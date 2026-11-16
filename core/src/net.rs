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
//! no limits. The counts are 64-bit; once `taken` is full the network
//! refuses input and leaves what it did not take with the host. The network
//! does not change, split, join or answer packets, and no packet changes its
//! routes.
//!
//! A world wires host `h` with `net.at(h)`: the network then takes what is
//! stepped into it as sent by `h`, and gives `h` what is due for it.
//!
//! The work for a packet does not grow with the packets held. Each link
//! keeps its due packets in a heap, earliest first, so taking a packet in
//! or handing one out moves one item along one path of its link's heap.
//! Packets a window holds wait in the order taken, and are looked at again
//! only when the clock passes the start or stop of a window, which happens
//! at most twice per window in a whole run.

use crate::heap::{self, Before};
use crate::table::{Fold, fold_in};
use crate::{Source, Time};
use alloc::vec::Vec;

mod header;
mod setup;

pub use header::{Address, Prefix};
pub use setup::{Condition, Config, Link, Window};

use header::destination;
use setup::{Rule, after};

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
    pub packet: P,
    pub reason: Reason,
}

/// Packets dropped, by reason.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    pub malformed: u64,
    pub unrouted: u64,
    pub full: u64,
    pub condition: u64,
}

impl Counts {
    fn count(&mut self, reason: Reason) {
        match reason {
            Reason::Malformed => self.malformed += 1,
            Reason::Unrouted => self.unrouted += 1,
            Reason::Full => self.full += 1,
            Reason::Condition => self.condition += 1,
        }
    }
}

/// A packet with its due time, in its destination link's heap. `ordinal`
/// is its place in the order the network took packets.
struct Due<P> {
    packet: P,
    ordinal: u64,
    due: u128,
}

/// Earliest due first, first taken among equals.
impl<P> Before for Due<P> {
    fn before(&self, other: &Self) -> bool {
        if self.due < other.due {
            return true;
        }
        if other.due < self.due {
            return false;
        }
        self.ordinal < other.ordinal
    }
}

/// A packet a window holds in the link to `target`, sent from `source`.
/// `base` is when it is due by the delay of both links; `pair` is the pair
/// of the windows between its ports.
struct Waiting<P> {
    packet: P,
    ordinal: u64,
    source: usize,
    target: usize,
    base: u128,
    pair: usize,
}

/// One link's packets: the first `scheduled` rows of `rows` are its heap
/// of packets with a due time, and `held` counts those and the packets a
/// window holds for it.
struct Lane<P> {
    rows: Vec<Option<Due<P>>>,
    scheduled: usize,
    held: usize,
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
    /// `base` is when it is due by the delay of both links.
    Held {
        target: usize,
        base: u128,
        pair: usize,
    },
}

/// The earliest a link's first packet is due, or now if it is overdue.
struct Earliest {
    now: Time,
}

impl<P> Fold<Lane<P>, (), Option<u128>> for Earliest {
    fn row(&self, best: Option<u128>, lane: &Lane<P>, _: &()) -> Option<u128> {
        if lane.scheduled == 0 {
            return best;
        }
        match &lane.rows[0] {
            Some(first) => sooner(best, later(first.due, self.now)),
            None => best,
        }
    }
}

/// The first start or stop after `now` of a window whose ports have a
/// packet a window holds: the first time such a packet may be let go.
struct Pending<'a> {
    now: Time,
    waiting: &'a [usize],
}

impl Fold<Rule, (), Option<Time>> for Pending<'_> {
    fn row(&self, best: Option<Time>, rule: &Rule, _: &()) -> Option<Time> {
        if self.waiting[rule.pair] == 0 {
            return best;
        }
        after(&rule.window, self.now, best)
    }
}

/// The network over a `Config`. Packets are any type that reads as a whole
/// IP packet.
pub struct Network<P> {
    config: Config,
    /// Each port's link.
    lanes: Vec<Lane<P>>,
    /// The packets a window holds, in the order taken, in the first
    /// `holding` rows.
    waiting: Vec<Option<Waiting<P>>>,
    holding: usize,
    /// How many of them each pair of windows holds, by pair.
    pairs: Vec<usize>,
    /// The first start or stop of a window after now: until then no held
    /// packet's condition changes.
    edge: Option<Time>,
    /// The port the next step comes from and the next pull goes to.
    at: usize,
    now: Time,
    held: u64,
    taken: u64,
    delivered: u64,
    drops: Counts,
}

/// The later of a due time and now.
fn later(due: u128, now: Time) -> u128 {
    let now = now.0 as u128;
    if due < now { now } else { due }
}

/// The earlier of `best` and `at`; `None` is never.
fn sooner(best: Option<u128>, at: u128) -> Option<u128> {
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
    pub fn new(config: Config) -> Self {
        let mut lanes = Vec::new();
        while lanes.len() < config.ports() {
            lanes.push(Lane {
                rows: Vec::new(),
                scheduled: 0,
                held: 0,
            });
        }
        let mut pairs = Vec::new();
        while pairs.len() < config.rules().len() {
            pairs.push(0);
        }
        let edge = config.edge(Time(0));
        Self {
            config,
            lanes,
            waiting: Vec::new(),
            holding: 0,
            pairs,
            edge,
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
    pub fn at(&mut self, port: usize) -> &mut Self {
        self.at = port;
        self
    }

    pub fn config(&self) -> &Config {
        &self.config
    }

    /// The network's time: the latest a step has brought it to.
    pub fn now(&self) -> Time {
        self.now
    }

    /// Every packet the network has taken. At `u64::MAX` it takes no more.
    pub fn taken(&self) -> u64 {
        self.taken
    }

    /// Every packet a host has pulled.
    pub fn delivered(&self) -> u64 {
        self.delivered
    }

    /// Every packet dropped, by reason.
    pub fn drops(&self) -> Counts {
        self.drops
    }

    /// The packets in links now. Taken is delivered plus dropped plus held.
    pub fn held(&self) -> u64 {
        self.held
    }

    /// Brings the network to `now`. When the clock passes the start or stop
    /// of a window, each packet a window holds is looked at again, in the
    /// order taken, and is dropped, given its due time, or held on.
    fn advance<F: FnMut(Dropped<P>)>(&mut self, now: Time, notes: &mut F) {
        if self.now.0 < now.0 {
            self.now = now;
        }
        let Some(edge) = self.edge else {
            return;
        };
        if self.now.0 < edge.0 {
            return;
        }
        let mut read = 0;
        let mut kept = 0;
        while read < self.holding {
            if let Some(waiting) = self.waiting[read].take() {
                if let Some(waiting) = self.reconsider(waiting, notes) {
                    self.waiting[kept] = Some(waiting);
                    kept += 1;
                }
            }
            read += 1;
        }
        self.holding = kept;
        self.edge = self.config.edge(self.now);
    }

    /// Looks again at a packet a window holds, and gives it back if a
    /// window holds it still. A released packet keeps its port and is due
    /// the window's delay after the later of now and its time by the links.
    fn reconsider<F: FnMut(Dropped<P>)>(
        &mut self,
        waiting: Waiting<P>,
        notes: &mut F,
    ) -> Option<Waiting<P>> {
        match self
            .config
            .condition(self.now, waiting.source, waiting.target)
        {
            Condition::Hold => Some(waiting),
            Condition::Drop => {
                self.pairs[waiting.pair] -= 1;
                self.lanes[waiting.target].held -= 1;
                self.held -= 1;
                self.drops.count(Reason::Condition);
                notes(Dropped {
                    packet: waiting.packet,
                    reason: Reason::Condition,
                });
                None
            }
            Condition::Open(extra) => {
                self.pairs[waiting.pair] -= 1;
                let due = later(waiting.base, self.now) + extra as u128;
                self.schedule(
                    waiting.target,
                    Due {
                        packet: waiting.packet,
                        ordinal: waiting.ordinal,
                        due,
                    },
                );
                None
            }
        }
    }

    /// Puts a packet with its due time into the heap of the link to
    /// `target`.
    fn schedule(&mut self, target: usize, row: Due<P>) {
        let lane = &mut self.lanes[target];
        heap::push(&mut lane.rows, lane.scheduled, row);
        lane.scheduled += 1;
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
        let base = self.now.0 as u128 + near.delay as u128 + far.delay as u128;
        let fate = match self.config.deciding(self.now, source, target) {
            Some(rule) => match rule.window.effect {
                Condition::Drop => return Fate::Drop(Reason::Condition),
                Condition::Hold => Fate::Held {
                    target,
                    base,
                    pair: rule.pair,
                },
                Condition::Open(extra) => Fate::Due {
                    target,
                    due: base + extra as u128,
                },
            },
            None => Fate::Due { target, due: base },
        };
        if far.holds <= self.lanes[target].held {
            return Fate::Drop(Reason::Full);
        }
        fate
    }

    /// Hands the host on `port` its earliest due packet, first taken among
    /// equals.
    fn deliver(&mut self, port: usize) -> Option<P> {
        if port >= self.lanes.len() {
            return None;
        }
        let now = self.now.0 as u128;
        let lane = &mut self.lanes[port];
        if lane.scheduled == 0 {
            return None;
        }
        let due = match &lane.rows[0] {
            Some(first) => first.due,
            None => return None,
        };
        if now < due {
            return None;
        }
        match heap::pop(&mut lane.rows, lane.scheduled) {
            Some(row) => {
                lane.scheduled -= 1;
                lane.held -= 1;
                self.held -= 1;
                self.delivered += 1;
                Some(row.packet)
            }
            None => None,
        }
    }

    /// The next time the network wants a step: now if a packet is due and
    /// not pulled, else the earliest due time of a packet, or start or stop
    /// of a window between the ports of a held packet. `None` when no
    /// packet is due and no window boundary can release a held one, which
    /// includes a packet held by a window that never stops. A due time can
    /// be later than the clock goes, so it is a `u128` on the clock's scale.
    fn wake(&self) -> Option<u128> {
        let best = fold_in(&self.lanes, &Earliest { now: self.now }, None);
        let pending = Pending {
            now: self.now,
            waiting: &self.pairs,
        };
        match fold_in(self.config.rules(), &pending, None) {
            Some(boundary) => sooner(best, boundary.0 as u128),
            None => best,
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
        let source = self.at;
        let fate = self.fate(source, packet.as_ref());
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
                        ordinal,
                        due,
                    },
                );
            }
            Fate::Held { target, base, pair } => {
                self.lanes[target].held += 1;
                self.held += 1;
                self.pairs[pair] += 1;
                let waiting = Waiting {
                    packet,
                    ordinal,
                    source,
                    target,
                    base,
                    pair,
                };
                heap::place(&mut self.waiting, self.holding, waiting);
                self.holding += 1;
            }
        }
    }
}

/// The earliest due packet for the current port.
impl<P> Source<P> for Network<P> {
    fn next(&mut self) -> Option<P> {
        let port = self.at;
        self.deliver(port)
    }
}

#[cfg(test)]
mod tests;
