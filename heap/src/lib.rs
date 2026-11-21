//! Memory for pools from the system heap, for sizes known only at run time.
//!
//! The pools are core's own, unchanged: a boxed slice is one more kind of
//! memory the caller provides. The size is chosen once, when the memory is
//! made, and nothing grows after that.
#![no_std]

extern crate alloc;

use alloc::boxed::Box;
use alloc::vec;

use fictionet_core::pool::{FreeList, Slot};

/// `count` free slots for a [`FreeList`].
#[must_use]
pub fn slots<T>(count: usize) -> Box<[Slot<T>]> {
    (0..count).map(|_| Slot::empty()).collect()
}

/// A pool of `count` objects of type `T`.
#[must_use]
pub fn pool<T>(count: usize) -> FreeList<T, Box<[Slot<T>]>> {
    FreeList::new(slots(count))
}

/// `len` octets, all zero: a connection's buffer, or the memory a packet
/// pool cuts into slots.
#[must_use]
pub fn octets(len: usize) -> Box<[u8]> {
    vec![0; len].into_boxed_slice()
}

/// `count` slots for a packet pool.
#[must_use]
pub fn packet_slots<'b>(count: usize) -> Box<[fictionet_packets::Slot<'b>]> {
    (0..count)
        .map(|_| fictionet_packets::Slot::empty())
        .collect()
}

#[cfg(test)]
mod tests {
    use alloc::vec::Vec;

    use fictionet_core::pool::example::{Buffers, Connections};
    use fictionet_core::pool::{Packet, Pool};

    #[test]
    fn a_million_objects_go_out_and_come_back() {
        const COUNT: usize = 1_000_000;
        let mut pool = super::pool::<u32>(COUNT);
        let mut held = Vec::with_capacity(COUNT);
        for value in 0..COUNT {
            held.push(pool.take(value as u32).expect("room"));
        }
        assert!(!pool.room());
        assert_eq!(pool.take(7).err(), Some(7));
        let old = held.swap_remove(400_000);
        assert_eq!(pool.give(old), Some(400_000));
        assert_eq!(pool.get(&old), None);
        let new = pool.take(9).expect("the freed slot");
        assert_eq!(pool.get(&new), Some(&9));
        assert_eq!(pool.get(&old), None);
        for (value, handle) in held.iter().enumerate().take(1000) {
            assert_eq!(pool.get(handle), Some(&(value as u32)));
        }
        for handle in core::mem::take(&mut held) {
            assert!(pool.give(handle).is_some());
        }
        assert!(pool.give(new).is_some());
        for value in 0..COUNT {
            held.push(pool.take(value as u32).expect("room again"));
        }
        assert!(!pool.room());
    }

    #[test]
    fn the_example_engine_runs_on_heap_connections_and_buffers() {
        let mut engine = Connections::new(super::pool(2));
        let first = engine
            .open(Buffers {
                receive: super::octets(4),
                send: super::octets(4),
            })
            .expect("room");
        assert_eq!(engine.arrive(&first, &[1, 2, 3, 4, 5]), 4);
        let back = engine.close(first).expect("open");
        assert_eq!(&back.receive[..], &[1, 2, 3, 4]);
    }

    #[test]
    fn a_packet_pool_on_the_heap() {
        let mut memory = super::octets(1500 * 1000);
        let packets =
            fictionet_packets::Pool::new(super::packet_slots(1000), &mut memory[..], 1500);
        assert_eq!(packets.free(), 1000);
        let frame = packets.take(60).expect("room");
        let inner = frame.part(14, 60).expect("inside");
        assert_eq!(inner.as_ref().len(), 46);
        assert_eq!(packets.free(), 999);
        drop(inner);
        assert_eq!(packets.free(), 1000);
    }
}
