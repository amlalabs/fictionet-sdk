//! One TCP connection's memory on the heap: every place a boxed slice,
//! sized when it is made.

use alloc::boxed::Box;
use core::marker::PhantomData;

use fictionet_core::pool::{FreeList, Id, Packets, Slot};
use fictionet_engine_tcp::host::{self, Arenas, Bucket, Row};
use fictionet_engine_tcp::rules::Raw;
use fictionet_engine_tcp::send::{Owed, Sent};
use fictionet_engine_tcp::{Event, Memory, Parts, TcpConnection};

/// A connection's [`Memory`] on the heap, with the pool `K` and buffers
/// `F`. It is built with the allocator once, before the connection runs.
pub struct Heap<K, F>(PhantomData<(K, F)>);

impl<K: Packets, F: AsRef<[u8]> + AsMut<[u8]>> Memory for Heap<K, F> {
    type Packet = K::Packet;
    type Packets = K;
    type Buffer = F;
    type Bitmap = Box<[u64]>;
    type Sent = Box<[Sent]>;
    type Ip = Box<[Option<Owed<K::Packet>>]>;
    type User = Box<[Option<Event<Self>>]>;
    type Deferred = Box<[Option<Raw<K::Packet>>]>;
}

/// The sizes of a [`Heap`] memory.
#[derive(Clone, Copy, Debug)]
pub struct Sizes {
    /// Retransmission entries.
    pub sent: usize,
    /// What is owed to IP.
    pub ip: usize,
    /// Events for the application.
    pub user: usize,
    /// Deferred segments.
    pub deferred: usize,
    /// Words in each bitmap.
    pub words: usize,
}

/// `n` places, each `f()`.
fn places<T>(n: usize, f: impl Fn() -> T) -> Box<[T]> {
    (0..n).map(|_| f()).collect()
}

impl<K: Packets, F: AsRef<[u8]> + AsMut<[u8]>> Heap<K, F> {
    /// One connection's memory, every place empty, of the `sizes` given,
    /// on the pool `packets`.
    #[must_use]
    pub fn parts(sizes: Sizes, packets: K) -> Parts<Self> {
        Parts {
            packets,
            held: places(sizes.words, || 0),
            board: places(sizes.words, || 0),
            sent: places(sizes.sent, || Sent::EMPTY),
            ip: places(sizes.ip, || None),
            user: places(sizes.user, || None),
            deferred: places(sizes.deferred, || None),
        }
    }
}

/// A host's memory on the heap (`fictionet_engine_tcp::host::Memory`):
/// its records in a pool of boxed slots, named by the pool's handle, the
/// index's buckets, and the spare connection memory, each a boxed slice.
impl<K: Packets, F: AsRef<[u8]> + AsMut<[u8]>> host::Memory for Heap<K, F> {
    type Handle = Id;
    type Rows = FreeList<Row<TcpConnection<Self>, Id>, Box<[Slot<Row<TcpConnection<Self>, Id>>]>>;
    type Buckets = Box<[Bucket<Id>]>;
    type Spare = Box<[Option<Parts<Self>>]>;
}

/// The sizes of a host's memory on the heap.
#[derive(Clone, Copy, Debug)]
pub struct HostSizes {
    /// Records the host holds at once: connections, records in LISTEN,
    /// and closed records not yet taken.
    pub records: usize,
    /// Each record's connection memory.
    pub connection: Sizes,
}

impl<K: Packets + Clone, F: AsRef<[u8]> + AsMut<[u8]>> Heap<K, F> {
    /// A host's memory: `sizes.records` free records, twice as many
    /// buckets (a power of two, at least two), and one spare connection
    /// memory for each record, each on the pool `packets`, and the host's
    /// own handle of the pool, for its resets.
    #[must_use]
    pub fn host(sizes: HostSizes, packets: &K) -> Arenas<Self> {
        let buckets = (2 * sizes.records).max(2).next_power_of_two();
        Arenas {
            rows: crate::pool(sizes.records),
            buckets: places(buckets, Bucket::empty),
            spare: places(sizes.records, || {
                Some(Self::parts(sizes.connection, packets.clone()))
            }),
            packets: packets.clone(),
        }
    }
}
