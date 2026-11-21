//! Memory for pools from the system heap, for sizes known only at run time.
//!
//! The pools are core's own, unchanged: a boxed slice is one more kind of
//! memory the caller provides. The size is chosen once, when the memory is
//! made, and nothing grows after that.
#![no_std]

extern crate alloc;

use alloc::boxed::Box;
use alloc::vec;

use fictionet_core::pool::{FreeList, Id, Packets, Slot};
use fictionet_engine_link::{Frame, Memory, Pools, Row, Timer, ToIp};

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

/// A link's memory from the heap, sized when it is made: the link
/// (`fictionet_engine_link::Link<Link<K>>`) takes its packets from `K`.
pub struct Link<K> {
    marker: core::marker::PhantomData<K>,
}

impl<K: Packets> Memory for Link<K> {
    type Packet = K::Packet;
    type Packets = K;
    type Rows = Box<[Slot<Row<K::Packet>>]>;
    type Buckets = Box<[Option<Id>]>;
    type Timers = Box<[Option<Timer>]>;
    type Down = Box<[Option<Frame<Self>>]>;
    type Up = Box<[Option<ToIp<Self>>]>;
}

impl<K: Packets> Link<K> {
    /// Memory for `rows` rows: the next power of two of buckets, two timer
    /// places a row, `down` places for frames and `up` for items to IP.
    #[must_use]
    pub fn pools(rows: usize, down: usize, up: usize, packets: K) -> Pools<Self> {
        Pools {
            rows: slots(rows),
            buckets: vec![None; rows.next_power_of_two()].into_boxed_slice(),
            timers: vec![None; 2 * rows].into_boxed_slice(),
            down: (0..down).map(|_| None).collect(),
            up: (0..up).map(|_| None).collect(),
            packets,
        }
    }
}

pub mod sockets;
pub mod tcp;
pub mod udp;

#[cfg(test)]
mod tests {
    use alloc::vec::Vec;

    use fictionet_core::pool::{Packet, Pool};
    use fictionet_core_examples::pool::{Buffers, Connections};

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

    /// An endpoint that names a remote socket.
    #[derive(Clone, Copy)]
    struct Remote;

    impl fictionet_engine_sockets::Endpoint for Remote {
        fn remote_specified(&self) -> bool {
            true
        }
    }

    #[test]
    fn a_socket_layer_on_the_heap_opens_a_connection() {
        use fictionet_core::{Down, FromIter, SM, Source, Time};
        use fictionet_engine_sockets::{Command, TcpCommand, sockets, streams};

        type Mem = super::sockets::Heap<
            Remote,
            u32,
            u8,
            &'static [u8],
            (),
            (),
            u8,
            u8,
            u8,
            &'static [u8],
            u8,
        >;
        let mut layer = super::sockets::sockets::<
            Remote,
            u32,
            u8,
            &'static [u8],
            (),
            (),
            u8,
            u8,
            u8,
            &'static [u8],
            u8,
        >(1000, 16, 1000);
        let open: Command<Mem> = sockets::Command::Open {
            endpoint: Remote,
            receive: 1,
            send: 2,
        };
        let _ = SM::<Down<Command<Mem>>>::step(
            &mut layer,
            Time(0),
            &mut FromIter([Down(open)].into_iter()),
        );
        let sent = Source::<Down<TcpCommand<Mem>>>::next(&mut layer);
        assert!(matches!(
            sent,
            Some(Down(streams::Command::Open {
                receive: 1,
                send: 2,
                ..
            }))
        ));
    }
}
