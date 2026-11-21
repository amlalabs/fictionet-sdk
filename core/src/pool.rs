//! Pools: memory the caller provides, given out one object at a time.
//!
//! An engine is generic over [`Pool`] and cannot tell which memory is
//! under it. [`FreeList`] sits on any slots the caller provides: a borrowed
//! slice, an array, or a boxed slice from the heap. Its size is not in its
//! type, and taking or giving back a slot is one step, whatever the size.
//!
//! The packets that cross between machines come from one packet pool for
//! the whole network. Engines see it through [`Packets`] and the handles it
//! gives through [`Packet`]; the pool itself is outside the translated code.

pub mod example;

/// Gives objects of type `T`, each named by a handle.
pub trait Pool<T> {
    /// Names one object in the pool.
    type Handle;
    /// Whether `take` puts a value in the pool now.
    fn room(&self) -> bool;
    /// Puts `value` in the pool, or gives it back when there is no room.
    ///
    /// # Errors
    ///
    /// `value` itself, when the pool has no free slot.
    fn take(&mut self, value: T) -> Result<Self::Handle, T>;
    /// The object `handle` names, if it is still there.
    fn get(&self, handle: &Self::Handle) -> Option<&T>;
    /// The object `handle` names, to change in place.
    fn get_mut(&mut self, handle: &Self::Handle) -> Option<&mut T>;
    /// Takes the object out and frees its slot. The handle, and every copy
    /// of it, names nothing from then on.
    fn give(&mut self, handle: Self::Handle) -> Option<T>;
}

/// The index of a slot, with the slot's generation when the handle was
/// made. A slot's generation goes up each time its object is given back, so
/// a handle kept after `give` names nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Id {
    index: usize,
    generation: u32,
}

impl Id {
    /// The index of the slot it names: where a table beside the pool, as
    /// long as the pool, keeps what goes with the slot.
    #[must_use]
    pub const fn index(&self) -> usize {
        self.index
    }
}

/// The `next` of the last free slot: no slot has this index.
const END: usize = usize::MAX;

/// What a slot holds.
#[derive(Debug)]
enum State<T> {
    /// Free, with the index of the next free slot.
    Free(usize),
    /// An object.
    Taken(T),
    /// Given back at the last generation. It is never taken again, so no
    /// handle ever names two objects.
    Retired,
}

/// One slot of a [`FreeList`].
#[derive(Debug)]
pub struct Slot<T> {
    generation: u32,
    state: State<T>,
}

impl<T> Slot<T> {
    /// A free slot.
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            generation: 0,
            state: State::Free(END),
        }
    }
}

/// A pool over the slots the caller provides.
///
/// Free slots form a list threaded through the slots themselves, so `take`
/// and `give` are one step each. Slots the pool has not reached yet are taken in order and
/// need no setting up, so building the pool is one step too.
#[derive(Debug)]
pub struct FreeList<T, S> {
    slots: S,
    /// The first free slot that has been used before, or `END`.
    free: usize,
    /// Slots from this index on have not been taken yet.
    fresh: usize,
    marker: core::marker::PhantomData<T>,
}

impl<T, S: AsRef<[Slot<T>]> + AsMut<[Slot<T>]>> FreeList<T, S> {
    /// A pool over the caller's slots, every one of them free.
    #[must_use]
    pub const fn new(slots: S) -> Self {
        Self {
            slots,
            free: END,
            fresh: 0,
            marker: core::marker::PhantomData,
        }
    }
}

impl<T, S: AsRef<[Slot<T>]> + AsMut<[Slot<T>]>> Pool<T> for FreeList<T, S> {
    type Handle = Id;

    fn room(&self) -> bool {
        let slots: &[Slot<T>] = self.slots.as_ref();
        self.free < slots.len() || self.fresh < slots.len()
    }

    fn take(&mut self, value: T) -> Result<Id, T> {
        let head = self.free;
        let slots: &mut [Slot<T>] = self.slots.as_mut();
        if let Some(slot) = slots.get_mut(head) {
            let State::Free(next) = slot.state else {
                return Err(value);
            };
            slot.state = State::Taken(value);
            self.free = next;
            return Ok(Id {
                index: head,
                generation: slot.generation,
            });
        }
        let index = self.fresh;
        match slots.get_mut(index) {
            Some(slot) => {
                slot.state = State::Taken(value);
                self.fresh = index + 1;
                Ok(Id {
                    index,
                    generation: slot.generation,
                })
            }
            None => Err(value),
        }
    }

    fn get(&self, handle: &Id) -> Option<&T> {
        if handle.index >= self.fresh {
            return None;
        }
        let slots: &[Slot<T>] = self.slots.as_ref();
        let Some(slot) = slots.get(handle.index) else {
            return None;
        };
        if slot.generation != handle.generation {
            return None;
        }
        match &slot.state {
            State::Taken(value) => Some(value),
            State::Free(_) | State::Retired => None,
        }
    }

    fn get_mut(&mut self, handle: &Id) -> Option<&mut T> {
        if handle.index >= self.fresh {
            return None;
        }
        let slots: &mut [Slot<T>] = self.slots.as_mut();
        let Some(slot) = slots.get_mut(handle.index) else {
            return None;
        };
        if slot.generation != handle.generation {
            return None;
        }
        match &mut slot.state {
            State::Taken(value) => Some(value),
            State::Free(_) | State::Retired => None,
        }
    }

    fn give(&mut self, handle: Id) -> Option<T> {
        if handle.index >= self.fresh {
            return None;
        }
        let head = self.free;
        let slots: &mut [Slot<T>] = self.slots.as_mut();
        let Some(slot) = slots.get_mut(handle.index) else {
            return None;
        };
        if slot.generation != handle.generation {
            return None;
        }
        if slot.generation == u32::MAX {
            return match core::mem::replace(&mut slot.state, State::Retired) {
                State::Taken(value) => Some(value),
                other => {
                    slot.state = other;
                    None
                }
            };
        }
        match core::mem::replace(&mut slot.state, State::Free(head)) {
            State::Taken(value) => {
                slot.generation += 1;
                self.free = handle.index;
                Some(value)
            }
            other => {
                slot.state = other;
                None
            }
        }
    }
}

/// A packet handle: its octets, read and written in place. Whoever holds
/// the handle owns the packet's slot; dropping it gives the slot back to
/// the pool it came from.
pub trait Packet: AsRef<[u8]> + AsMut<[u8]> + Sized {
    /// The same packet, narrowed to the octets from `start` up to `end` of
    /// the ones it shows now. Nothing is copied. `None`, and the slot goes
    /// back, when the range is not inside the packet.
    #[must_use]
    fn part(self, start: usize, end: usize) -> Option<Self>;
}

/// Gives packets: the network's packet pool, as a machine that makes
/// packets sees it. Such a machine is given one when it is built.
pub trait Packets {
    /// The handle of one packet.
    type Packet: Packet;
    /// A packet of `len` octets, or nothing when the pool has no slot that
    /// big free.
    fn take(&mut self, len: usize) -> Option<Self::Packet>;
}

#[cfg(test)]
mod tests {
    use super::{FreeList, Id, Pool, Slot};

    #[test]
    fn a_handle_kept_after_give_names_nothing() {
        let mut slots = [const { Slot::empty() }; 1];
        let mut pool = FreeList::new(&mut slots[..]);
        let old = pool.take(7_u8).expect("room for one");
        assert!(!pool.room());
        assert_eq!(pool.give(old), Some(7));
        assert!(pool.room());
        let new = pool.take(9).expect("the slot is free again");
        assert_eq!(pool.get(&old), None);
        assert_eq!(pool.give(old), None);
        assert_eq!(pool.get(&new), Some(&9));
        assert_eq!(pool.take(1).err(), Some(1));
    }

    #[test]
    fn slots_go_out_in_order_then_come_back_last_given_first() {
        let mut pool = FreeList::new([const { Slot::empty() }; 3]);
        let a = pool.take('a').expect("room");
        let b = pool.take('b').expect("room");
        let c = pool.take('c').expect("room");
        assert_eq!(pool.take('d').err(), Some('d'));
        assert_eq!(pool.give(a), Some('a'));
        assert_eq!(pool.give(c), Some('c'));
        let c2 = pool.take('e').expect("room");
        let a2 = pool.take('f').expect("room");
        assert_eq!((c2.index, a2.index), (c.index, a.index));
        assert_eq!(pool.get(&b), Some(&'b'));
        if let Some(value) = pool.get_mut(&b) {
            *value = 'g';
        }
        assert_eq!(pool.give(b), Some('g'));
        assert_eq!(pool.get_mut(&b), None);
    }

    #[test]
    fn handles_outside_the_pool_name_nothing() {
        let mut pool = FreeList::new([const { Slot::empty() }; 2]);
        let taken = pool.take(1_u8).expect("room");
        let unreached = Id {
            index: 1,
            generation: 0,
        };
        let outside = Id {
            index: 5,
            generation: 0,
        };
        assert_eq!(pool.get(&unreached), None);
        assert_eq!(pool.get(&outside), None);
        assert_eq!(pool.give(outside), None);
        assert_eq!(pool.get(&taken), Some(&1));
    }

    #[test]
    fn a_slot_at_the_last_generation_retires() {
        let mut slots = [Slot {
            generation: u32::MAX - 1,
            state: super::State::Free(super::END),
        }];
        let mut pool = FreeList::new(&mut slots[..]);
        let first = pool.take(1_u8).expect("room");
        assert_eq!(pool.give(first), Some(1));
        let last = pool.take(2).expect("room");
        assert_eq!(last.generation, u32::MAX);
        assert_eq!(pool.give(last), Some(2));
        assert!(!pool.room());
        assert_eq!(pool.take(3).err(), Some(3));
        assert_eq!(pool.get(&last), None);
    }

    #[test]
    fn slots_left_by_an_earlier_pool_are_not_read_as_objects() {
        let mut slots = [const { Slot::empty() }; 2];
        let mut first = FreeList::new(&mut slots[..]);
        let kept = first.take(5_u8).expect("room");
        let mut second = FreeList::new(&mut slots[..]);
        assert_eq!(second.get(&kept), None);
        assert_eq!(second.give(kept), None);
        let fresh = second.take(6).expect("room");
        assert_eq!(second.get(&fresh), Some(&6));
    }
}
