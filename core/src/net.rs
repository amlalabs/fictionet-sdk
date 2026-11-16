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
//! cannot hold. That is the only limit: a step takes every packet the host
//! sends, and hands each dropped one back as a note in the same step. The
//! network does not change, split, join or answer packets, and no packet
//! changes its routes.
//!
//! A world wires host `h` with `net.at(h)`: the network then takes what is
//! stepped into it as sent by `h`, and gives `h` what is due for it.
//!
//! The work for a packet does not grow with the packets held. Each link
//! keeps its due packets in a heap, earliest first, so taking a packet in
//! or handing one out moves one item along one path of its link's heap.
//! Packets a window holds wait in one queue in the order taken, and are
//! looked at again only when the clock passes the start or stop of a
//! window, which happens at most twice per window in a whole run.

use crate::heap::{self, Before};
use crate::table::Fold;
use crate::{Queue, Source, Time};

mod header;
mod setup;

pub use header::{Address, Prefix};
pub use setup::{Condition, Config, Link, Window};

use header::destination;
use setup::after;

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
/// `base` is when it is due by the delay of both links.
struct Waiting<P> {
    packet: P,
    ordinal: u64,
    source: usize,
    target: usize,
    base: u128,
}

/// What a link holds: `scheduled` packets with a due time, in its heap,
/// and `held` packets in all, those a window holds included.
#[derive(Clone, Copy)]
struct Lane {
    scheduled: usize,
    held: usize,
}

/// What happens to a packet the network takes.
enum Fate {
    Drop(Reason),
    /// Held in the link to `target`; `extra` is the window's delay, or
    /// `None` while a window holds it.
    Keep {
        target: usize,
        base: u128,
        extra: Option<u64>,
    },
}

/// The first start or stop after `now` of a window whose ports have a
/// packet a window holds: the first time such a packet may be let go.
struct Pending<'a, const PORTS: usize> {
    now: Time,
    pairs: &'a [[usize; PORTS]; PORTS],
}

impl<const PORTS: usize> Fold<Window, (), Option<Time>> for Pending<'_, PORTS> {
    fn row(&self, best: Option<Time>, window: &Window, _: &()) -> Option<Time> {
        if self.pairs[window.from][window.to] == 0 {
            return best;
        }
        after(window, self.now, best)
    }
}

/// The network over `Config<PORTS, ROUTES, WINDOWS>`. Packets are any type
/// that reads as a whole IP packet. `SLOTS` places hold the packets in the
/// links: a network is made only when they are enough for all the links'
/// room, so a link that has room always has a place.
pub struct Network<
    P,
    const PORTS: usize,
    const ROUTES: usize,
    const WINDOWS: usize,
    const SLOTS: usize,
> {
    config: Config<PORTS, ROUTES, WINDOWS>,
    lanes: [Lane; PORTS],
    /// Each link's heap of due packets, in that link's places.
    rows: [Option<Due<P>>; SLOTS],
    /// The packets a window holds, in the order taken.
    waiting: Queue<Waiting<P>, SLOTS>,
    /// How many of them go from each port to each port.
    pairs: [[usize; PORTS]; PORTS],
    /// The first start or stop of a window after now: until then no held
    /// packet's condition changes.
    edge: Option<Time>,
    /// The port the next step comes from and the next pull goes to.
    at: usize,
    now: Time,
    held: usize,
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

impl<P, const PORTS: usize, const ROUTES: usize, const WINDOWS: usize, const SLOTS: usize>
    Network<P, PORTS, ROUTES, WINDOWS, SLOTS>
{
    /// A network with nothing in it, at time zero, or `None` when `SLOTS`
    /// places are fewer than the links hold together.
    pub fn new(config: Config<PORTS, ROUTES, WINDOWS>) -> Option<Self> {
        if config.room() > SLOTS {
            return None;
        }
        let edge = config.edge(Time(0));
        Some(Self {
            config,
            lanes: [Lane {
                scheduled: 0,
                held: 0,
            }; PORTS],
            rows: core::array::from_fn(|_| None),
            waiting: Queue::new(),
            pairs: [[0; PORTS]; PORTS],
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
        })
    }

    /// The network as seen from `port`: what is stepped in next is sent by
    /// that host, and what is pulled next is for it. A port with no link
    /// sends and gets nothing.
    pub fn at(&mut self, port: usize) -> &mut Self {
        self.at = port;
        self
    }

    pub fn config(&self) -> &Config<PORTS, ROUTES, WINDOWS> {
        &self.config
    }

    /// The network's time: the latest a step has brought it to.
    pub fn now(&self) -> Time {
        self.now
    }

    /// Every packet the network has taken.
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
    pub fn held(&self) -> usize {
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
        let mut left = self.waiting.len();
        while left > 0 {
            self.reconsider(notes);
            left -= 1;
        }
        self.edge = self.config.edge(self.now);
    }

    /// Looks again at the first packet a window holds. A packet held on
    /// goes behind the others; a released packet keeps its port and is due
    /// the window's delay after the later of now and its time by the links.
    fn reconsider<F: FnMut(Dropped<P>)>(&mut self, notes: &mut F) {
        let Some(held) = self.waiting.pop() else {
            return;
        };
        match self.config.condition(self.now, held.source, held.target) {
            Condition::Hold => {
                let _ = self.waiting.push(held);
            }
            Condition::Drop => {
                self.pairs[held.source][held.target] -= 1;
                self.lanes[held.target].held -= 1;
                self.held -= 1;
                self.drops.count(Reason::Condition);
                notes(Dropped {
                    packet: held.packet,
                    reason: Reason::Condition,
                });
            }
            Condition::Open(extra) => {
                self.pairs[held.source][held.target] -= 1;
                let due = later(held.base, self.now) + extra as u128;
                self.schedule(
                    held.target,
                    Due {
                        packet: held.packet,
                        ordinal: held.ordinal,
                        due,
                    },
                );
            }
        }
    }

    /// Puts a packet with its due time into the heap of the link to
    /// `target`.
    fn schedule(&mut self, target: usize, row: Due<P>) {
        let Some(start) = self.config.start(target) else {
            return;
        };
        heap::push(&mut self.rows, start, self.lanes[target].scheduled, row);
        self.lanes[target].scheduled += 1;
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
        let extra = match self.config.condition(self.now, source, target) {
            Condition::Drop => return Fate::Drop(Reason::Condition),
            Condition::Hold => None,
            Condition::Open(extra) => Some(extra),
        };
        if far.holds <= self.lanes[target].held {
            return Fate::Drop(Reason::Full);
        }
        Fate::Keep {
            target,
            base,
            extra,
        }
    }

    /// Hands the host on `port` its earliest due packet, first taken among
    /// equals.
    fn deliver(&mut self, port: usize) -> Option<P> {
        if !self.config.attached(port) {
            return None;
        }
        let Some(start) = self.config.start(port) else {
            return None;
        };
        let Some(due) = self.first_due(port) else {
            return None;
        };
        if (self.now.0 as u128) < due {
            return None;
        }
        let scheduled = self.lanes[port].scheduled;
        match heap::pop(&mut self.rows, start, scheduled) {
            Some(row) => {
                self.lanes[port].scheduled -= 1;
                self.lanes[port].held -= 1;
                self.held -= 1;
                self.delivered += 1;
                Some(row.packet)
            }
            None => None,
        }
    }

    /// The next time the network wants a step: now if a packet is due and
    /// not pulled, else the earliest due time of a packet, or start or stop
    /// of a window that may let a held packet go. `None` when no packet is
    /// due and no window boundary can release a held one, which includes a
    /// packet held by a window that never stops. A due time can be later
    /// than the clock goes, so it is a `u128` on the clock's scale.
    fn wake(&self) -> Option<u128> {
        let mut best = None;
        let mut port = 0;
        while port < PORTS {
            best = self.lane_wake(port, best);
            port += 1;
        }
        let pending = Pending {
            now: self.now,
            pairs: &self.pairs,
        };
        match self.config.windows().fold(&pending, None) {
            Some(boundary) => sooner(best, boundary.0 as u128),
            None => best,
        }
    }

    /// The earlier of `best` and when the first packet of the link at
    /// `port` is due, or now if it is overdue.
    fn lane_wake(&self, port: usize, best: Option<u128>) -> Option<u128> {
        match self.first_due(port) {
            Some(due) => sooner(best, later(due, self.now)),
            None => best,
        }
    }

    /// When the first packet in the heap of the link at `port` is due.
    fn first_due(&self, port: usize) -> Option<u128> {
        let Some(start) = self.config.start(port) else {
            return None;
        };
        if port >= PORTS {
            return None;
        }
        if self.lanes[port].scheduled == 0 {
            return None;
        }
        if start >= SLOTS {
            return None;
        }
        // A heap's first row holds its least item.
        match &self.rows[start] {
            Some(first) => Some(first.due),
            None => None,
        }
    }
}

impl<
    P: AsRef<[u8]>,
    const PORTS: usize,
    const ROUTES: usize,
    const WINDOWS: usize,
    const SLOTS: usize,
> Network<P, PORTS, ROUTES, WINDOWS, SLOTS>
{
    /// Brings the network to `now` and takes every packet in `inputs` as
    /// sent from the current port. Each packet dropped in the step goes to
    /// `notes` with its reason, in order: first those a window drops as the
    /// clock moves, in the order taken, then those taken now.
    ///
    /// Returns whether the port has a link, and so took the packets (a port
    /// with no link takes none and leaves them in `inputs`), and the next
    /// time the network wants a step.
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

    /// Takes every packet in `inputs` from the current port.
    fn take<I: Source<P>, F: FnMut(Dropped<P>)>(&mut self, inputs: &mut I, notes: &mut F) {
        loop {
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
            Fate::Keep {
                target,
                base,
                extra,
            } => {
                self.lanes[target].held += 1;
                self.held += 1;
                match extra {
                    Some(extra) => self.schedule(
                        target,
                        Due {
                            packet,
                            ordinal,
                            due: base + extra as u128,
                        },
                    ),
                    None => {
                        self.pairs[source][target] += 1;
                        let _ = self.waiting.push(Waiting {
                            packet,
                            ordinal,
                            source,
                            target,
                            base,
                        });
                    }
                }
            }
        }
    }
}

/// The earliest due packet for the current port.
impl<P, const PORTS: usize, const ROUTES: usize, const WINDOWS: usize, const SLOTS: usize> Source<P>
    for Network<P, PORTS, ROUTES, WINDOWS, SLOTS>
{
    fn next(&mut self) -> Option<P> {
        let port = self.at;
        self.deliver(port)
    }
}

#[cfg(test)]
mod tests;
