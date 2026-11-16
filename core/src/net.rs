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
//! cannot hold. The network does not change, split, join or answer packets,
//! and no packet changes its routes.
//!
//! A world wires host `h` with `net.at(h)`: the network then takes what is
//! stepped into it as sent by `h`, and gives `h` what is due for it.

use crate::{SM, Source, Time};

mod header;
mod setup;

pub use header::{Address, Prefix};
pub use setup::{Condition, Config, Link, Window};

use header::destination;
use setup::sooner;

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

/// What became of a packet in a row.
#[derive(Clone, Copy)]
enum Slot {
    /// In the link to `target`, sent from `source`. `base` is when it is due
    /// by the delay of both links; `due` adds the window's delay, and is
    /// `None` while a window holds it.
    Held {
        source: usize,
        target: usize,
        base: u128,
        due: Option<u128>,
    },
    /// Dropped; its note is not pulled yet.
    Dropped(Reason),
}

struct Row<P> {
    packet: P,
    slot: Slot,
}

/// What happens to a packet the network takes.
enum Fate {
    Drop(Reason),
    Keep {
        target: usize,
        base: u128,
        due: Option<u128>,
    },
}

/// A held packet waiting on a window.
struct Waiting {
    source: usize,
    target: usize,
    base: u128,
}

/// A packet due for the host that pulls: its row and due time.
#[derive(Clone, Copy)]
struct Pick {
    at: usize,
    due: u128,
}

/// The network over `Config<PORTS, ROUTES, WINDOWS>`, holding at most
/// `SLOTS` packets in its links and dropped packets whose notes are not
/// pulled yet. Packets are any type that reads as a whole IP packet.
///
/// When every slot is in use the network takes no more packets: they stay
/// with the host until a pull frees a slot.
pub struct Network<
    P,
    const PORTS: usize,
    const ROUTES: usize,
    const WINDOWS: usize,
    const SLOTS: usize,
> {
    config: Config<PORTS, ROUTES, WINDOWS>,
    /// Packets held in each port's link.
    occupancy: [usize; PORTS],
    /// The first `used` rows, in the order their packets were taken.
    rows: [Option<Row<P>>; SLOTS],
    used: usize,
    /// Rows holding a dropped packet.
    notes: usize,
    /// The port the next step comes from and the next pull goes to.
    at: usize,
    now: Time,
    taken: u64,
    delivered: u64,
    drops: Counts,
}

/// The later of a due time and now.
fn later(due: u128, now: Time) -> u128 {
    let now = now.0 as u128;
    if due < now { now } else { due }
}

impl<P, const PORTS: usize, const ROUTES: usize, const WINDOWS: usize, const SLOTS: usize>
    Network<P, PORTS, ROUTES, WINDOWS, SLOTS>
{
    /// A network with nothing in it, at time zero.
    pub fn new(config: Config<PORTS, ROUTES, WINDOWS>) -> Self {
        Self {
            config,
            occupancy: [0; PORTS],
            rows: core::array::from_fn(|_| None),
            used: 0,
            notes: 0,
            at: 0,
            now: Time(0),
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
        self.used - self.notes
    }

    /// Brings the network to `now`: a packet a window holds is looked at
    /// again, and is dropped, given its due time, or held on.
    fn advance(&mut self, now: Time) {
        if self.now.0 < now.0 {
            self.now = now;
        }
        let mut at = 0;
        while at < self.used {
            self.release(at);
            at += 1;
        }
    }

    /// The held packet in row `at`, if it waits on a window.
    fn waiting(&self, at: usize) -> Option<Waiting> {
        match &self.rows[at] {
            Some(row) => match row.slot {
                Slot::Held {
                    source,
                    target,
                    base,
                    due,
                } => match due {
                    Some(_) => None,
                    None => Some(Waiting {
                        source,
                        target,
                        base,
                    }),
                },
                Slot::Dropped(_) => None,
            },
            None => None,
        }
    }

    /// Looks again at row `at` if a window holds its packet. A released
    /// packet keeps its port and is due the window's delay after the later
    /// of now and its time by the links.
    fn release(&mut self, at: usize) {
        let Some(held) = self.waiting(at) else {
            return;
        };
        let slot = match self.config.condition(self.now, held.source, held.target) {
            Condition::Hold => return,
            Condition::Drop => {
                self.occupancy[held.target] -= 1;
                self.notes += 1;
                self.drops.count(Reason::Condition);
                Slot::Dropped(Reason::Condition)
            }
            Condition::Open(extra) => Slot::Held {
                source: held.source,
                target: held.target,
                base: held.base,
                due: Some(later(held.base, self.now) + extra as u128),
            },
        };
        if let Some(row) = &mut self.rows[at] {
            row.slot = slot;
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
        let base = self.now.0 as u128 + near.delay as u128 + far.delay as u128;
        let extra = match self.config.condition(self.now, source, target) {
            Condition::Drop => return Fate::Drop(Reason::Condition),
            Condition::Hold => None,
            Condition::Open(extra) => Some(extra),
        };
        if far.holds <= self.occupancy[target] {
            return Fate::Drop(Reason::Full);
        }
        match extra {
            Some(extra) => Fate::Keep {
                target,
                base,
                due: Some(base + extra as u128),
            },
            None => Fate::Keep {
                target,
                base,
                due: None,
            },
        }
    }

    /// The earliest due packet for `port`, first taken among equals.
    fn chosen(&self, port: usize) -> Option<usize> {
        let mut best = None;
        let mut at = 0;
        while at < self.used {
            best = self.earlier(at, port, best);
            at += 1;
        }
        match best {
            Some(pick) => Some(pick.at),
            None => None,
        }
    }

    /// Row `at` if its packet is due now for `port` and before `best`, else
    /// `best`. Rows are in the order taken, so the first of equals stays.
    fn earlier(&self, at: usize, port: usize, best: Option<Pick>) -> Option<Pick> {
        let (target, due) = match &self.rows[at] {
            Some(row) => match row.slot {
                Slot::Held {
                    target,
                    due: Some(due),
                    ..
                } => (target, due),
                Slot::Held { due: None, .. } => return best,
                Slot::Dropped(_) => return best,
            },
            None => return best,
        };
        if target != port {
            return best;
        }
        if (self.now.0 as u128) < due {
            return best;
        }
        match best {
            Some(pick) => {
                if due < pick.due {
                    Some(Pick { at, due })
                } else {
                    best
                }
            }
            None => Some(Pick { at, due }),
        }
    }

    /// Takes row `at` out and moves the rows after it up one, so the rest
    /// stay in the order taken.
    fn remove(&mut self, at: usize) -> Option<Row<P>> {
        if at >= self.used {
            return None;
        }
        let row = self.rows[at].take();
        let mut from = at + 1;
        while from < self.used {
            let moved = self.rows[from].take();
            self.rows[from - 1] = moved;
            from += 1;
        }
        self.used -= 1;
        row
    }

    /// Hands the host on `port` its next due packet.
    fn deliver(&mut self, port: usize) -> Option<P> {
        if !self.config.attached(port) {
            return None;
        }
        let Some(at) = self.chosen(port) else {
            return None;
        };
        match self.remove(at) {
            Some(Row {
                packet,
                slot: Slot::Held { target, .. },
            }) => {
                self.occupancy[target] -= 1;
                self.delivered += 1;
                Some(packet)
            }
            _ => None,
        }
    }

    /// The first row holding a dropped packet.
    fn first_note(&self) -> Option<usize> {
        let mut at = 0;
        while at < self.used {
            if let Some(Row {
                slot: Slot::Dropped(_),
                ..
            }) = &self.rows[at]
            {
                return Some(at);
            }
            at += 1;
        }
        None
    }

    /// The note of the first dropped packet not pulled yet.
    fn note(&mut self) -> Option<Dropped<P>> {
        if self.notes == 0 {
            return None;
        }
        let Some(at) = self.first_note() else {
            return None;
        };
        match self.remove(at) {
            Some(Row {
                packet,
                slot: Slot::Dropped(reason),
            }) => {
                self.notes -= 1;
                Some(Dropped { packet, reason })
            }
            _ => None,
        }
    }

    /// The next time the network wants a step: now if a packet is due and
    /// not pulled, else the earliest due time or window boundary of a held
    /// packet. `None` when nothing is held, or the time is past the clock.
    fn wake(&self) -> Option<Time> {
        let mut best = None;
        let mut at = 0;
        while at < self.used {
            best = self.row_wake(at, best);
            at += 1;
        }
        match best {
            Some(due) => {
                if due <= u64::MAX as u128 {
                    Some(Time(due as u64))
                } else {
                    None
                }
            }
            None => None,
        }
    }

    fn row_wake(&self, at: usize, best: Option<u128>) -> Option<u128> {
        match &self.rows[at] {
            Some(row) => match row.slot {
                Slot::Held {
                    source,
                    target,
                    due,
                    ..
                } => match due {
                    Some(due) => sooner(best, later(due, self.now)),
                    None => match self.config.boundary(self.now, source, target) {
                        Some(boundary) => sooner(best, boundary),
                        None => best,
                    },
                },
                Slot::Dropped(_) => best,
            },
            None => best,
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
    /// Takes `packet` from the current port into the next free row.
    fn arrive(&mut self, packet: P) {
        let source = self.at;
        let fate = self.fate(source, packet.as_ref());
        self.taken += 1;
        let slot = match fate {
            Fate::Drop(reason) => {
                self.drops.count(reason);
                self.notes += 1;
                Slot::Dropped(reason)
            }
            Fate::Keep { target, base, due } => {
                self.occupancy[target] += 1;
                Slot::Held {
                    source,
                    target,
                    base,
                    due,
                }
            }
        };
        self.rows[self.used] = Some(Row { packet, slot });
        self.used += 1;
    }

    /// Takes packets from `inputs` while a row is free.
    fn pull<I: Source<P>>(&mut self, inputs: &mut I) {
        while self.used < SLOTS {
            match inputs.next() {
                Some(packet) => self.arrive(packet),
                None => return,
            }
        }
    }
}

/// Brings the network to `now`, takes what the current port sends while a
/// slot is free, and gives the next time it wants a step.
impl<
    P: AsRef<[u8]>,
    const PORTS: usize,
    const ROUTES: usize,
    const WINDOWS: usize,
    const SLOTS: usize,
> SM<P> for Network<P, PORTS, ROUTES, WINDOWS, SLOTS>
{
    fn step<I: Source<P>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        self.advance(now);
        if self.config.attached(self.at) {
            self.pull(inputs);
        }
        self.wake()
    }
}

/// The next due packet for the current port.
impl<P, const PORTS: usize, const ROUTES: usize, const WINDOWS: usize, const SLOTS: usize> Source<P>
    for Network<P, PORTS, ROUTES, WINDOWS, SLOTS>
{
    fn next(&mut self) -> Option<P> {
        let port = self.at;
        self.deliver(port)
    }
}

/// Dropped packets, in the order the network took them.
impl<P, const PORTS: usize, const ROUTES: usize, const WINDOWS: usize, const SLOTS: usize>
    Source<Dropped<P>> for Network<P, PORTS, ROUTES, WINDOWS, SLOTS>
{
    fn next(&mut self) -> Option<Dropped<P>> {
        self.note()
    }
}

#[cfg(test)]
mod tests;
