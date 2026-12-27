//! The packets that wait, in the order they came, and the one at hand.

use crate::memory::{Held, Slot};
use crate::room::Room;

/// No slot.
pub const END: usize = usize::MAX;

/// The slots: those of the packets that wait, oldest first, the free ones, and
/// that of the packet at hand.
#[derive(Clone)]
pub struct Queue<P> {
    slots: P,
    first: usize,
    last: usize,
    free: usize,
    at_hand: usize,
}

/// A packet of the queue, with the slot before it.
#[derive(Clone, Copy)]
pub struct Place {
    before: usize,
    pub at: usize,
}

impl<P: Room<Item = Slot<MTU>>, const MTU: usize> Queue<P> {
    /// A queue with nothing in it. `slots` has one at least.
    pub fn new(mut slots: P) -> Self {
        let all = slots.all_mut();
        let mut free = END;
        let mut at = 1;
        while at < all.len() {
            all[at].next = free;
            free = at;
            at += 1;
        }
        Self {
            slots,
            first: END,
            last: END,
            free,
            at_hand: 0,
        }
    }

    /// How many slots there are.
    pub fn len(&self) -> usize {
        self.slots.all().len()
    }

    /// The packet at hand.
    pub fn at_hand(&self) -> &Slot<MTU> {
        &self.slots.all()[self.at_hand]
    }

    /// The packet at hand, to change.
    pub fn at_hand_mut(&mut self) -> &mut Slot<MTU> {
        &mut self.slots.all_mut()[self.at_hand]
    }

    /// The slot `at`.
    pub fn slot(&self, at: usize) -> &Slot<MTU> {
        &self.slots.all()[at]
    }

    /// Notes that `sent` data octets of the packet in the slot `at` have
    /// gone.
    pub fn has_sent(&mut self, at: usize, sent: usize) {
        self.slots.all_mut()[at].held.sent = sent;
    }

    /// Notes that the packet in the slot `at` waits for the lookup of its next
    /// hop.
    pub fn is_asked(&mut self, at: usize) {
        self.slots.all_mut()[at].held.is_asked = true;
    }

    /// Whether a slot is free.
    pub fn has_free(&self) -> bool {
        self.free < self.len()
    }

    /// Takes a free slot, if there is one.
    pub fn take_free(&mut self) -> Option<usize> {
        let at = self.free;
        if at >= self.len() {
            return None;
        }
        self.free = self.slots.all()[at].next;
        Some(at)
    }

    /// Frees the slot `at`, which no packet holds.
    pub fn give_back(&mut self, at: usize) {
        self.slots.all_mut()[at].next = self.free;
        self.free = at;
    }

    /// Puts the packet at hand at the end of the queue, held as `held`. The
    /// next one at hand gets the slot `at`, which no packet holds.
    pub fn append(&mut self, held: Held, at: usize) {
        let new = self.at_hand;
        let last = self.last;
        let all = self.slots.all_mut();
        all[new].held = held;
        all[new].next = END;
        if last < all.len() {
            all[last].next = new;
        } else {
            self.first = new;
        }
        self.last = new;
        self.at_hand = at;
    }

    /// The oldest packet.
    pub fn first(&self) -> Option<Place> {
        self.place(END, self.first)
    }

    /// The packet after the one in `place`.
    pub fn after(&self, place: Place) -> Option<Place> {
        self.place(place.at, self.slots.all()[place.at].next)
    }

    /// Takes the packet in `place` out of the queue, and gives the one after
    /// it. Its slot is not free yet.
    pub fn remove(&mut self, place: Place) -> Option<Place> {
        let Place { before, at } = place;
        let all = self.slots.all_mut();
        let next = all[at].next;
        if before < all.len() {
            all[before].next = next;
        } else {
            self.first = next;
        }
        if self.last == at {
            self.last = before;
        }
        self.place(before, next)
    }

    fn place(&self, before: usize, at: usize) -> Option<Place> {
        if at >= self.len() {
            return None;
        }
        Some(Place { before, at })
    }
}
