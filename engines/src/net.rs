//! The network. Each host is attached at a port, on a link with its own
//! delay, and is reached by address through one router. A packet taken is
//! delivered to the port its destination routes to, after the delay of both
//! links, or it is dropped at a counted place. Nothing else happens to it.
//!
//! The network reads only a packet's destination. Packets wait in the link
//! until the host on its far end pulls them, so a host that takes nothing
//! fills its link, and the link drops what it cannot hold.
//!
//! A world wires host `h` with `net.at(h)`: the network then takes what is
//! stepped into it as sent by `h`, and gives `h` what has arrived for it.

use crate::ip::Address;
use crate::shape::Timed;
use alloc::collections::VecDeque;
use alloc::vec::Vec;
use fictionet_core::Time;

mod front;

/// A packet from the host on port `from`, with its destination read.
struct Sent<P> {
    from: usize,
    to: Option<Address>,
    packet: P,
}

/// A host's link: its delay each way, and how many packets it holds on the
/// way to the host.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Link {
    pub delay: u64,
    pub holds: usize,
}

/// Where packets were dropped, by place.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Drops {
    /// No destination could be read.
    pub malformed: u64,
    /// No route for the destination, or no link at either end.
    pub unrouted: u64,
    /// The link to the destination was holding all it can.
    pub full: u64,
}

/// The counted place where a packet was dropped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place {
    Malformed,
    Unrouted,
    Full,
}

/// One dropped packet, retained until the world pulls its note.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dropped {
    pub at: Time,
    pub from: usize,
    pub to: Option<Address>,
    pub place: Place,
}

#[derive(Clone, Copy)]
struct Route {
    prefix: Address,
    length: u8,
    port: usize,
}

struct Flight<P> {
    due: Time,
    order: u64,
    port: usize,
    packet: P,
}

/// What happens to a packet the network takes. Conditions on links will
/// add their own fates here.
#[derive(Clone, Copy)]
enum Fate {
    Malformed,
    Unrouted,
    Full,
    Due { port: usize, at: Time },
}

enum Slot<P> {
    Empty,
    Held(Flight<P>),
}

pub struct Net<P> {
    links: Vec<Link>,
    routes: Vec<Route>,
    slots: Vec<Slot<P>>,
    notes: VecDeque<Dropped>,
    at: usize,
    now: Time,
    taken: u64,
    delivered: u64,
    drops: Drops,
}

impl<P> Default for Net<P> {
    fn default() -> Self {
        Self::new()
    }
}

impl<P> Net<P> {
    pub const fn new() -> Self {
        Self {
            links: Vec::new(),
            routes: Vec::new(),
            slots: Vec::new(),
            notes: VecDeque::new(),
            at: 0,
            now: Time(0),
            taken: 0,
            delivered: 0,
            drops: Drops {
                malformed: 0,
                unrouted: 0,
                full: 0,
            },
        }
    }

    /// Attaches a host on a new link. Gives the host's port.
    pub fn attach(&mut self, link: Link) -> usize {
        let port = self.links.len();
        self.links.push(link);
        port
    }

    /// Adds a prefix route. The longest match wins, first added among
    /// equals. A length beyond the address family is refused.
    pub fn route(&mut self, prefix: Address, length: u8, port: usize) -> bool {
        let width = match prefix {
            Address::V4(_) => 32,
            Address::V6(_) => 128,
        };
        if length > width {
            return false;
        }
        self.routes.push(Route {
            prefix,
            length,
            port,
        });
        true
    }

    /// The network as seen from `port`: what is stepped in next is sent
    /// by that host, and what is pulled next is for it.
    pub fn at(&mut self, port: usize) -> &mut Self {
        self.at = port;
        self
    }

    /// Every packet the network has taken.
    pub const fn taken(&self) -> u64 {
        self.taken
    }

    /// Every packet a host has pulled.
    pub const fn delivered(&self) -> u64 {
        self.delivered
    }

    /// Every packet dropped, by place.
    pub const fn drops(&self) -> Drops {
        self.drops
    }

    /// Packets in links now.
    pub fn held(&self) -> usize {
        let mut count = 0usize;
        let mut i = 0usize;
        while i < self.slots.len() {
            if let Some(Slot::Held(_)) = self.slots.get(i) {
                count = count.saturating_add(1);
            }
            i = i.saturating_add(1);
        }
        count
    }

    fn lookup(&self, to: Address) -> Option<usize> {
        let mut found = None;
        let mut longest = 0u8;
        let mut i = 0usize;
        while i < self.routes.len() {
            if let Some(route) = self.routes.get(i)
                && (found.is_none() || route.length > longest)
                && matches(route.prefix, to, route.length)
            {
                found = Some(route.port);
                longest = route.length;
            }
            i = i.saturating_add(1);
        }
        found
    }

    fn holding(&self, port: usize) -> usize {
        let mut count = 0usize;
        let mut i = 0usize;
        while i < self.slots.len() {
            if let Some(Slot::Held(flight)) = self.slots.get(i)
                && flight.port == port
            {
                count = count.saturating_add(1);
            }
            i = i.saturating_add(1);
        }
        count
    }

    fn free(&self) -> Option<usize> {
        let mut found = None;
        let mut i = 0usize;
        while i < self.slots.len() && found.is_none() {
            if let Some(Slot::Empty) = self.slots.get(i) {
                found = Some(i);
            }
            i = i.saturating_add(1);
        }
        found
    }

    fn place(&mut self, flight: Flight<P>) {
        let at = self.free();
        match at {
            Some(i) => match self.slots.get_mut(i) {
                Some(slot) => match slot {
                    Slot::Empty => *slot = Slot::Held(flight),
                    Slot::Held(_) => self.slots.push(Slot::Held(flight)),
                },
                None => self.slots.push(Slot::Held(flight)),
            },
            None => self.slots.push(Slot::Held(flight)),
        }
    }

    /// The slot holding the first packet due at `port` by now: the earliest
    /// due, then the first taken.
    fn first(&self, port: usize) -> Option<usize> {
        let mut found = None;
        let mut due = 0u64;
        let mut order = 0u64;
        let mut i = 0usize;
        while i < self.slots.len() {
            if let Some(Slot::Held(flight)) = self.slots.get(i)
                && flight.port == port
                && flight.due.0 <= self.now.0
                && (found.is_none()
                    || flight.due.0 < due
                    || (flight.due.0 == due && flight.order < order))
            {
                found = Some(i);
                due = flight.due.0;
                order = flight.order;
            }
            i = i.saturating_add(1);
        }
        found
    }

    /// Hands the host on `port` its next packet that is due.
    fn deliver(&mut self, port: usize) -> Option<P> {
        match self.first(port) {
            Some(at) => match self.slots.get_mut(at) {
                Some(slot) => match core::mem::replace(slot, Slot::Empty) {
                    Slot::Held(flight) => {
                        self.delivered = self.delivered.saturating_add(1);
                        Some(flight.packet)
                    }
                    Slot::Empty => None,
                },
                None => None,
            },
            None => None,
        }
    }

    /// What happens to a packet sent now from `from` to `to`.
    fn fate(&self, now: Time, from: usize, to: Option<Address>) -> Fate {
        let Some(to) = to else {
            return Fate::Malformed;
        };
        let Some(port) = self.lookup(to) else {
            return Fate::Unrouted;
        };
        match (self.links.get(from), self.links.get(port)) {
            (Some(near), Some(far)) => {
                if self.holding(port) >= far.holds {
                    Fate::Full
                } else {
                    let at = Time(now.0.saturating_add(near.delay.saturating_add(far.delay)));
                    Fate::Due { port, at }
                }
            }
            _ => Fate::Unrouted,
        }
    }

    fn arrive(&mut self, now: Time, sent: Sent<P>) {
        let Sent { from, to, packet } = sent;
        self.taken = self.taken.saturating_add(1);
        match self.fate(now, from, to) {
            Fate::Malformed => {
                self.drops.malformed = self.drops.malformed.saturating_add(1);
                self.notes.push_back(Dropped {
                    at: now,
                    from,
                    to,
                    place: Place::Malformed,
                });
            }
            Fate::Unrouted => {
                self.drops.unrouted = self.drops.unrouted.saturating_add(1);
                self.notes.push_back(Dropped {
                    at: now,
                    from,
                    to,
                    place: Place::Unrouted,
                });
            }
            Fate::Full => {
                self.drops.full = self.drops.full.saturating_add(1);
                self.notes.push_back(Dropped {
                    at: now,
                    from,
                    to,
                    place: Place::Full,
                });
            }
            Fate::Due { port, at } => {
                let flight = Flight {
                    due: at,
                    order: self.taken,
                    port,
                    packet,
                };
                self.place(flight);
            }
        }
    }

    /// Whether a packet became due after `before`, up to `now`.
    fn arrived(&self, before: Time, now: Time) -> bool {
        let mut found = false;
        let mut i = 0usize;
        while i < self.slots.len() && !found {
            if let Some(Slot::Held(flight)) = self.slots.get(i)
                && before.0 < flight.due.0
                && flight.due.0 <= now.0
            {
                found = true;
            }
            i = i.saturating_add(1);
        }
        found
    }

    /// The earliest time a held packet is due after now.
    fn next_due(&self) -> Option<Time> {
        let mut first: Option<Time> = None;
        let mut i = 0usize;
        while i < self.slots.len() {
            if let Some(Slot::Held(flight)) = self.slots.get(i)
                && self.now.0 < flight.due.0
            {
                first = match first {
                    Some(at) if at.0 <= flight.due.0 => Some(at),
                    _ => Some(flight.due),
                };
            }
            i = i.saturating_add(1);
        }
        first
    }
}

fn matches(a: Address, b: Address, length: u8) -> bool {
    match (a, b) {
        (Address::V4(x), Address::V4(y)) => prefix(x.as_slice(), y.as_slice(), length),
        (Address::V6(x), Address::V6(y)) => prefix(x.as_slice(), y.as_slice(), length),
        _ => false,
    }
}

fn prefix(a: &[u8], b: &[u8], length: u8) -> bool {
    let mut left = length;
    let mut i = 0usize;
    while left > 0 {
        match (a.get(i), b.get(i)) {
            (Some(x), Some(y)) => {
                let shift = 8u8.saturating_sub(left);
                if (*x >> shift) != (*y >> shift) {
                    return false;
                }
            }
            _ => return false,
        }
        left = left.saturating_sub(8);
        i = i.saturating_add(1);
    }
    true
}

impl<P> Timed for Net<P> {
    fn tick(&mut self, now: Time) -> bool {
        let before = self.now;
        if self.now.0 < now.0 {
            self.now = now;
        }
        self.arrived(before, self.now)
    }
    fn wake(&self) -> Option<Time> {
        self.next_due()
    }
}

#[cfg(test)]
mod tests;
