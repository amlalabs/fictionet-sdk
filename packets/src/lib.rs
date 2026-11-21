//! The network's one packet pool, in safe Rust.
//!
//! A packet's octets sit in one slot of the pool, cut from memory the
//! caller provides. What moves between machines, and between hosts, is a
//! [`Handle`]: the slot's number and a range. Whoever holds the handle owns
//! the slot and reads and writes its octets in place. Narrowing a handle
//! copies nothing. When the handle is dropped, the slot goes back to the
//! pool. Taking a slot and giving it back are one step each: the free slots
//! are a list threaded through the slots.
//!
//! A machine that makes packets is given `&Pool` when it is built and takes
//! slots through [`fictionet_core::pool::Packets`]. A machine that only
//! passes packets on needs no pool: the handle is enough.
#![no_std]

use core::cell::Cell;

use fictionet_core::pool::{Packet, Packets};

/// The `next` of the last free slot: no slot has this index.
const END: usize = usize::MAX;

/// One slot of the pool: its octets while it is free, and the next free
/// slot.
pub struct Slot<'b> {
    octets: Cell<Option<&'b mut [u8]>>,
    next: Cell<usize>,
}

impl Slot<'_> {
    /// A slot with no octets yet. [`Pool::new`] gives it its octets.
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            octets: Cell::new(None),
            next: Cell::new(END),
        }
    }
}

impl core::fmt::Debug for Slot<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Slot")
            .field("next", &self.next)
            .finish_non_exhaustive()
    }
}

/// A packet pool over the caller's slots and octets.
#[derive(Debug)]
pub struct Pool<'b, S> {
    slots: S,
    free: Cell<usize>,
    size: usize,
    marker: core::marker::PhantomData<&'b mut [u8]>,
}

impl<'b, S: AsRef<[Slot<'b>]>> Pool<'b, S> {
    /// Cuts `memory` into slots of `size` octets, one for each of `slots`
    /// in order, as many as fit. A slot that gets no octets is never given
    /// out.
    pub fn new(slots: S, memory: &'b mut [u8], size: usize) -> Self {
        let mut rest = memory;
        let mut cut = 0;
        for slot in slots.as_ref() {
            if rest.len() < size {
                break;
            }
            let (octets, after) = core::mem::take(&mut rest).split_at_mut(size);
            rest = after;
            slot.octets.set(Some(octets));
            cut += 1;
        }
        // Thread the free list through the slots that got octets, first
        // slot first.
        let mut free = END;
        for (index, slot) in slots.as_ref().iter().enumerate().take(cut).rev() {
            slot.next.set(free);
            free = index;
        }
        Self {
            slots,
            free: Cell::new(free),
            size,
            marker: core::marker::PhantomData,
        }
    }

    /// The octets of each slot.
    #[must_use]
    pub const fn size(&self) -> usize {
        self.size
    }

    /// A packet of `len` octets, or nothing when `len` is more than a slot
    /// holds or no slot is free.
    pub fn take(&self, len: usize) -> Option<Handle<'_, 'b>> {
        if len > self.size {
            return None;
        }
        let slots = self.slots.as_ref();
        let index = self.free.get();
        let slot = slots.get(index)?;
        let octets = slot.octets.take()?;
        self.free.set(slot.next.get());
        Some(Handle {
            slots,
            free: &self.free,
            index,
            octets,
            start: 0,
            end: len,
        })
    }

    /// How many slots are free. This walks the free list.
    #[must_use]
    pub fn free(&self) -> usize {
        let slots = self.slots.as_ref();
        let mut count = 0;
        let mut at = self.free.get();
        while let Some(slot) = slots.get(at) {
            count += 1;
            at = slot.next.get();
        }
        count
    }
}

/// The pool as a machine that makes packets sees it.
impl<'p, 'b, S: AsRef<[Slot<'b>]>> Packets for &'p Pool<'b, S> {
    type Packet = Handle<'p, 'b>;

    fn take(&mut self, len: usize) -> Option<Handle<'p, 'b>> {
        Pool::take(*self, len)
    }
}

/// One packet. It owns its slot's octets and shows the ones from `start`
/// up to `end`. Dropping it gives the slot back to its pool.
#[derive(Debug)]
pub struct Handle<'p, 'b> {
    slots: &'p [Slot<'b>],
    free: &'p Cell<usize>,
    index: usize,
    octets: &'b mut [u8],
    start: usize,
    end: usize,
}

impl AsRef<[u8]> for Handle<'_, '_> {
    fn as_ref(&self) -> &[u8] {
        &self.octets[self.start..self.end]
    }
}

impl AsMut<[u8]> for Handle<'_, '_> {
    fn as_mut(&mut self) -> &mut [u8] {
        &mut self.octets[self.start..self.end]
    }
}

impl Packet for Handle<'_, '_> {
    fn part(mut self, start: usize, end: usize) -> Option<Self> {
        if start > end || end > self.end - self.start {
            return None;
        }
        self.end = self.start + end;
        self.start += start;
        Some(self)
    }
}

impl Drop for Handle<'_, '_> {
    fn drop(&mut self) {
        if let Some(slot) = self.slots.get(self.index) {
            slot.octets.set(Some(core::mem::take(&mut self.octets)));
            slot.next.set(self.free.get());
            self.free.set(self.index);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Pool, Slot};
    use fictionet_core::pool::{Packet, Packets};

    /// A machine that makes packets holds a reference to the pool.
    struct Maker<P> {
        packets: P,
    }

    impl<P: Packets> Maker<P> {
        fn frame(&mut self, header: u8, payload: &[u8]) -> Option<P::Packet> {
            let mut packet = self.packets.take(1 + payload.len())?;
            let octets = packet.as_mut();
            octets[0] = header;
            octets[1..].copy_from_slice(payload);
            Some(packet)
        }
    }

    /// A machine that only passes a packet up narrows it past its header.
    fn strip<P: Packet>(packet: P) -> Option<P> {
        let len = packet.as_ref().len();
        packet.part(1, len)
    }

    #[test]
    fn one_packet_pool_serves_two_hosts_with_no_copy() {
        let mut memory = [0_u8; 64];
        let slots = [const { Slot::empty() }; 4];
        let packets = Pool::new(&slots[..], &mut memory, 16);
        let mut host_a = Maker { packets: &packets };
        let mut host_b = Maker { packets: &packets };
        assert_eq!(packets.free(), 4);

        let from_a = host_a.frame(0xAA, b"hello").expect("room");
        let from_b = host_b.frame(0xBB, b"hi").expect("room");
        assert_eq!(packets.free(), 2);

        // Host B's stack receives A's frame: the same slot, a narrower range.
        let at = from_a.as_ref().as_ptr();
        let at_b = strip(from_a).expect("inside");
        assert_eq!(at_b.as_ref(), b"hello");
        assert_eq!(at_b.as_ref().as_ptr(), at.wrapping_add(1));
        // A lossy link drops B's frame: the slot goes back.
        drop(from_b);
        assert_eq!(packets.free(), 3);
        drop(at_b);
        assert_eq!(packets.free(), 4);
    }

    #[test]
    fn the_pool_runs_out_and_recovers() {
        let mut memory = [0_u8; 70];
        let slots = [const { Slot::empty() }; 5];
        // Only four slots of 16 fit in 70 octets; the fifth is never given.
        let packets = Pool::new(&slots[..], &mut memory, 16);
        assert_eq!(packets.free(), 4);
        let held: [_; 4] = core::array::from_fn(|_| packets.take(16));
        assert!(held.iter().all(Option::is_some));
        assert!(packets.take(1).is_none());
        drop(held);
        assert!(packets.take(17).is_none());
        assert!(packets.take(16).is_some());
        assert_eq!(packets.free(), 4);
    }

    #[test]
    fn a_part_outside_the_packet_gives_the_slot_back() {
        let mut memory = [0_u8; 8];
        let slots = [const { Slot::empty() }; 1];
        let packets = Pool::new(&slots[..], &mut memory, 8);
        let packet = packets.take(4).expect("room");
        let inner = packet.part(1, 3).expect("inside");
        assert_eq!(inner.as_ref().len(), 2);
        assert!(inner.part(1, 3).is_none());
        assert_eq!(packets.free(), 1);
    }

    #[test]
    fn a_slot_given_back_is_the_next_one_taken() {
        let mut memory = [0_u8; 6];
        let slots = [const { Slot::empty() }; 3];
        let packets = Pool::new(&slots[..], &mut memory, 2);
        let first = packets.take(2).expect("room");
        let second = packets.take(2).expect("room");
        let at = second.as_ref().as_ptr();
        drop(second);
        let again = packets.take(1).expect("room");
        assert_eq!(again.as_ref().as_ptr(), at);
        drop(first);
    }
}
