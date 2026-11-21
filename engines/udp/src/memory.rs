//! The engine's memory as one type: `Memory` names IP's view, the link
//! facts, the packets and every pool the engine is built on, so the engine
//! has one type parameter. `Pools` holds the values, given once when the
//! engine is built. Two memories are ready: `Fixed`, sized in its type and
//! held inline, and `Heap`, sized when it is made.

extern crate alloc;

use alloc::vec::Vec;
use core::marker::PhantomData;

use fictionet_core::endpoints::Ip;
use fictionet_core::pool::{FreeList, Id, Packet, Packets, Pool, Slot};

use crate::{Entry, IcmpError, Row, Waiting};

/// All the memory the engine is built on, as one type.
pub trait Memory {
    /// IP's view of the host's addresses and routes.
    type Ip: Ip;
    /// The link facts IP passes up with a datagram.
    type Link;
    /// A packet handle.
    type Packet: Packet;
    /// The pool of receive-port rows.
    type Rows: Pool<Row<Self::Packet>, Handle = Id>;
    /// The pool of queue entries: the datagrams and reports after a
    /// receive port's oldest.
    type Entries: Pool<Entry<Self::Packet>, Handle = Id>;
    /// The pool of ICMP errors waiting to go up.
    type Reports: Pool<IcmpError<Self::Packet>, Handle = Id>;
    /// The ring of the places of the SENDs given to IP.
    type Sends: AsRef<[Waiting]> + AsMut<[Waiting]>;
    /// The buckets of the port index.
    type Index: AsRef<[Option<Id>]> + AsMut<[Option<Id>]>;
    /// The pool SENDs take their packets from.
    type Packets: Packets<Packet = Self::Packet>;
}

/// The values of a `Memory`, given once to `Udp::new`.
pub struct Pools<M: Memory> {
    /// The receive-port rows.
    pub rows: M::Rows,
    /// The queue entries.
    pub entries: M::Entries,
    /// The ICMP errors waiting to go up; an entry names one by its handle.
    pub reports: M::Reports,
    /// The places of the SENDs given to IP, until their results go up, as
    /// a ring. At least one.
    pub sends: M::Sends,
    /// The port index's buckets, every one `None`. At least one.
    pub index: M::Index,
    /// The packet pool SENDs are written into.
    pub packets: M::Packets,
}

/// A memory sized in its type and held inline. Nothing of it is allocated.
///
/// The caller makes its `Pools` with each pool's slots empty, as
/// `FreeList::new([const { Slot::empty() }; ROWS])`, and the ring and the
/// buckets as `[Waiting::EMPTY; SENDS]` and `[None; BUCKETS]`.
///
/// It holds `ROWS` receive ports, `ENTRIES` queue entries, `REPORTS` ICMP
/// errors, `SENDS` SEND places and `BUCKETS` buckets, over IP's view `I`,
/// link facts `L`, and packets `B` from the pool `K`.
pub struct Fixed<
    I,
    L,
    B,
    K,
    const ROWS: usize,
    const ENTRIES: usize,
    const REPORTS: usize,
    const SENDS: usize,
    const BUCKETS: usize,
>(PhantomData<(I, L, B, K)>);

impl<
    I: Ip,
    L,
    B: Packet,
    K: Packets<Packet = B>,
    const ROWS: usize,
    const ENTRIES: usize,
    const REPORTS: usize,
    const SENDS: usize,
    const BUCKETS: usize,
> Memory for Fixed<I, L, B, K, ROWS, ENTRIES, REPORTS, SENDS, BUCKETS>
{
    type Ip = I;
    type Link = L;
    type Packet = B;
    type Rows = FreeList<Row<B>, [Slot<Row<B>>; ROWS]>;
    type Entries = FreeList<Entry<B>, [Slot<Entry<B>>; ENTRIES]>;
    type Reports = FreeList<IcmpError<B>, [Slot<IcmpError<B>>; REPORTS]>;
    type Sends = [Waiting; SENDS];
    type Index = [Option<Id>; BUCKETS];
    type Packets = K;
}

/// A memory sized when it is made, on the heap, over IP's view `I`, link
/// facts `L`, packets `B` from the pool `K`. It is allocated once, by
/// `Pools::heap`; nothing after.
pub struct Heap<I, L, B, K>(PhantomData<(I, L, B, K)>);

impl<I: Ip, L, B: Packet, K: Packets<Packet = B>> Memory for Heap<I, L, B, K> {
    type Ip = I;
    type Link = L;
    type Packet = B;
    type Rows = FreeList<Row<B>, Allocated<Slot<Row<B>>>>;
    type Entries = FreeList<Entry<B>, Allocated<Slot<Entry<B>>>>;
    type Reports = FreeList<IcmpError<B>, Allocated<Slot<IcmpError<B>>>>;
    type Sends = Allocated<Waiting>;
    type Index = Allocated<Option<Id>>;
    type Packets = K;
}

/// Values on the heap, allocated once, read and written as a slice.
pub struct Allocated<T>(Vec<T>);

impl<T> AsRef<[T]> for Allocated<T> {
    fn as_ref(&self) -> &[T] {
        &self.0
    }
}

impl<T> AsMut<[T]> for Allocated<T> {
    fn as_mut(&mut self) -> &mut [T] {
        &mut self.0
    }
}

/// The sizes of a `Heap` memory.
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

/// `count` empty slots.
fn slots<T>(count: usize) -> Allocated<Slot<T>> {
    let mut made = Vec::with_capacity(count);
    let mut at = 0;
    while at < count {
        made.push(Slot::empty());
        at += 1;
    }
    Allocated(made)
}

/// `count` empty SEND places.
fn places(count: usize) -> Allocated<Waiting> {
    let mut made = Vec::with_capacity(count);
    let mut at = 0;
    while at < count {
        made.push(Waiting::EMPTY);
        at += 1;
    }
    Allocated(made)
}

/// `count` empty buckets.
fn buckets(count: usize) -> Allocated<Option<Id>> {
    let mut made = Vec::with_capacity(count);
    let mut at = 0;
    while at < count {
        made.push(None);
        at += 1;
    }
    Allocated(made)
}

impl<I: Ip, L, B: Packet, K: Packets<Packet = B>> Pools<Heap<I, L, B, K>> {
    /// Every pool empty, of the `sizes` given, over the packet pool
    /// `packets`.
    #[must_use]
    pub fn heap(sizes: Sizes, packets: K) -> Self {
        Self {
            rows: FreeList::new(slots(sizes.rows)),
            entries: FreeList::new(slots(sizes.entries)),
            reports: FreeList::new(slots(sizes.reports)),
            sends: places(sizes.sends),
            index: buckets(sizes.buckets),
            packets,
        }
    }
}
