//! The UDP engine's memory on the heap: its pools, its ring of SEND places
//! and its port index as boxed slices, sized when the engine is made.

use alloc::boxed::Box;
use alloc::vec;
use core::marker::PhantomData;

use fictionet_core::endpoints::Ip;
use fictionet_core::pool::{FreeList, Id, Packet, Packets, Slot};
use fictionet_engine_udp::{Entry, IcmpError, Memory, Pools, Row, Waiting};

/// The UDP engine's [`Memory`] on the heap, over IP's view `I`, link facts
/// `L`, and packets `B` from the pool `K`.
pub struct Heap<I, L, B, K>(PhantomData<(I, L, B, K)>);

impl<I: Ip, L, B: Packet, K: Packets<Packet = B>> Memory for Heap<I, L, B, K> {
    type Ip = I;
    type Link = L;
    type Packet = B;
    type Rows = FreeList<Row<B>, Box<[Slot<Row<B>>]>>;
    type Entries = FreeList<Entry<B>, Box<[Slot<Entry<B>>]>>;
    type Reports = FreeList<IcmpError<Self>, Box<[Slot<IcmpError<Self>>]>>;
    type Sends = Box<[Waiting]>;
    type Index = Box<[Option<Id>]>;
    type Packets = K;
}

/// The sizes of a [`Heap`] memory.
#[derive(Clone, Copy, Debug)]
pub struct Sizes {
    /// Receive ports.
    pub rows: usize,
    /// Queue entries.
    pub entries: usize,
    /// ICMP errors waiting to go up.
    pub reports: usize,
    /// SEND places.
    pub sends: usize,
    /// Buckets of the port index.
    pub buckets: usize,
}

impl<I: Ip, L, B: Packet, K: Packets<Packet = B>> Heap<I, L, B, K> {
    /// Every pool empty, of the `sizes` given, over the packet pool
    /// `packets`.
    #[must_use]
    pub fn pools(sizes: Sizes, packets: K) -> Pools<Self> {
        Pools {
            rows: crate::pool(sizes.rows),
            entries: crate::pool(sizes.entries),
            reports: crate::pool(sizes.reports),
            sends: vec![Waiting::EMPTY; sizes.sends].into_boxed_slice(),
            index: vec![None; sizes.buckets].into_boxed_slice(),
            packets,
        }
    }
}
