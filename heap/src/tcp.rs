//! One TCP connection's memory on the heap: every place a boxed slice,
//! sized when it is made.

use alloc::boxed::Box;
use core::marker::PhantomData;

use fictionet_core::pool::Packets;
use fictionet_engine_tcp::rules::Raw;
use fictionet_engine_tcp::send::{Owed, Sent};
use fictionet_engine_tcp::{Event, Memory, Parts};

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
