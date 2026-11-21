//! The link's memory: one type parameter, `M: Memory`, names all of it.
//!
//! A `Memory` names the packet type, the packet pool the link takes the
//! packets it makes from, and the storage of its rows, its index, its timer
//! heap and its two rings of what it owes: the frames for the wire and the
//! items for IP, each the shared record itself. The caller builds the storage
//! once, as [`Pools`], and hands it to [`Link::new`](crate::Link::new).
//! [`Fixed`] is storage in arrays of sizes fixed in its type, which never
//! allocates; the `fictionet-heap` crate gives storage sized at run time.

use fictionet_core::pool::{Id, Packet, Packets, Slot};
use fictionet_interface_frames::Frame;
use fictionet_interface_packets::ToIp;

use crate::rows::Row;
use crate::table::Timer;

/// All the memory of one link, named by one type.
pub trait Memory {
    /// A packet: a handle into the network's packet pool.
    type Packet: Packet;
    /// The packet pool, as the link takes the packets it makes from it.
    type Packets: Packets<Packet = Self::Packet>;
    /// The rows: neighbors, ARP entries, addresses, routers, prefixes,
    /// destinations and the packets waiting for an address.
    type Rows: AsRef<[Slot<Row<Self::Packet>>]> + AsMut<[Slot<Row<Self::Packet>>]>;
    /// The index's buckets: a power of two of them, at least one per row.
    type Buckets: AsRef<[Option<Id>]> + AsMut<[Option<Id>]>;
    /// The timer heap: at least two places per row.
    type Timers: AsRef<[Option<Timer>]> + AsMut<[Option<Timer>]>;
    /// The frames owed to the wire, as a ring: at least
    /// `queue_packets_max + 1` places.
    type Down: AsRef<[Option<Frame<Self::Packet>>]> + AsMut<[Option<Frame<Self::Packet>>]>;
    /// The items owed to IP, as a ring: at least two places per address
    /// the interface may hold, and two more.
    type Up: AsRef<[Option<ToIp<Self::Packet>>]> + AsMut<[Option<ToIp<Self::Packet>>]>;
}

/// A link's storage, given once when it is built.
pub struct Pools<M: Memory> {
    /// The rows, every one free.
    pub rows: M::Rows,
    /// The index's buckets.
    pub buckets: M::Buckets,
    /// The timer heap.
    pub timers: M::Timers,
    /// The ring of frames owed to the wire.
    pub down: M::Down,
    /// The ring of items owed to IP.
    pub up: M::Up,
    /// The packet pool.
    pub packets: M::Packets,
}

/// Where a ring's items are in its storage: the oldest at `start`, `len`
/// of them.
#[derive(Clone, Copy, Debug)]
pub struct Ring {
    pub(crate) start: usize,
    pub(crate) len: usize,
}

impl Ring {
    pub const EMPTY: Self = Self { start: 0, len: 0 };
}

/// Puts `item` after the newest item of `ring` in `places`. `false`, and
/// `item` is dropped, when the ring is full.
pub fn push<T>(places: &mut [Option<T>], ring: &mut Ring, item: T) -> bool {
    let size = places.len();
    if ring.len >= size {
        return false;
    }
    let mut at = ring.start + ring.len;
    if at >= size {
        at -= size;
    }
    places[at] = Some(item);
    ring.len += 1;
    true
}

/// Takes the oldest item of `ring` out of `places`.
pub const fn pop<T>(places: &mut [Option<T>], ring: &mut Ring) -> Option<T> {
    if ring.len == 0 {
        return None;
    }
    let item = places[ring.start].take();
    ring.start += 1;
    if ring.start >= places.len() {
        ring.start = 0;
    }
    ring.len -= 1;
    item
}

/// Storage in arrays: `ROWS` rows, `BUCKETS` buckets, `TIMERS` timer
/// places, `DOWN` and `UP` ring places, and the packet pool `K`. It never
/// allocates; the sizes are the type's.
pub struct Fixed<
    K,
    const ROWS: usize,
    const BUCKETS: usize,
    const TIMERS: usize,
    const DOWN: usize,
    const UP: usize,
> {
    marker: core::marker::PhantomData<K>,
}

impl<
    K: Packets,
    const ROWS: usize,
    const BUCKETS: usize,
    const TIMERS: usize,
    const DOWN: usize,
    const UP: usize,
> Memory for Fixed<K, ROWS, BUCKETS, TIMERS, DOWN, UP>
{
    type Packet = K::Packet;
    type Packets = K;
    type Rows = [Slot<Row<K::Packet>>; ROWS];
    type Buckets = [Option<Id>; BUCKETS];
    type Timers = [Option<Timer>; TIMERS];
    type Down = [Option<Frame<K::Packet>>; DOWN];
    type Up = [Option<ToIp<K::Packet>>; UP];
}

impl<
    K: Packets,
    const ROWS: usize,
    const BUCKETS: usize,
    const TIMERS: usize,
    const DOWN: usize,
    const UP: usize,
> Fixed<K, ROWS, BUCKETS, TIMERS, DOWN, UP>
{
    /// The storage, every place empty, over the packet pool `packets`.
    pub fn pools(packets: K) -> Pools<Self> {
        Pools {
            rows: core::array::from_fn(|_| Slot::empty()),
            buckets: core::array::from_fn(|_| None),
            timers: core::array::from_fn(|_| None),
            down: core::array::from_fn(|_| None),
            up: core::array::from_fn(|_| None),
            packets,
        }
    }
}
