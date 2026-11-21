//! Ready-made memories for the engine: [`Fixed`], every table an array
//! sized by the type, and [`Heap`], every table a boxed slice sized when it
//! is made. A user may write their own [`Memory`] instead, on any slices.

use core::marker::PhantomData;

use fictionet_core::net::Address;
use fictionet_core::pool::Packets;

use crate::engine::{Downward, Fragment, Ids, Memory, Owed, PathMtu, Reassembly, Route, Tables};
use crate::table::Row;

/// Memory held inline: `ROWS` rows for each queue, the reassemblies, the
/// route cache, the paths and the failed gateways, `FRAGMENTS` fragment
/// rows, and `HASHED` (a power of two) hash buckets of each index,
/// Identification buckets and sent stamps, over the packet pool `K`.
#[derive(Debug)]
pub struct Fixed<K, const ROWS: usize, const FRAGMENTS: usize, const HASHED: usize>(PhantomData<K>);

impl<K: Packets, const ROWS: usize, const FRAGMENTS: usize, const HASHED: usize> Memory
    for Fixed<K, ROWS, FRAGMENTS, HASHED>
{
    type Packet = K::Packet;
    type Packets = K;
    type Up = [Option<Owed<K::Packet>>; ROWS];
    type Down = [Option<Downward<K::Packet>>; ROWS];
    type Reassemblies = [Row<Reassembly>; ROWS];
    type Fragments = [Row<Fragment<K::Packet>>; FRAGMENTS];
    type Routes = [Row<Route>; ROWS];
    type Paths = [Row<PathMtu>; ROWS];
    type Failed = [Row<Address>; ROWS];
    type Ids = [Ids; HASHED];
    type Sent = [u64; HASHED];
    type Buckets = [usize; HASHED];
}

#[cfg(not(fictionet_model))]
impl<K: Packets, const ROWS: usize, const FRAGMENTS: usize, const HASHED: usize>
    Fixed<K, ROWS, FRAGMENTS, HASHED>
{
    /// The tables, every row empty, over the packet pool `packets`.
    pub fn tables(packets: K) -> Tables<Self> {
        Tables {
            packets,
            up: core::array::from_fn(|_| None),
            down: core::array::from_fn(|_| None),
            reassemblies: core::array::from_fn(|_| Row::EMPTY),
            reassembly_buckets: [0; HASHED],
            fragments: core::array::from_fn(|_| Row::EMPTY),
            routes: core::array::from_fn(|_| Row::EMPTY),
            route_buckets: [0; HASHED],
            paths: core::array::from_fn(|_| Row::EMPTY),
            path_buckets: [0; HASHED],
            failed: core::array::from_fn(|_| Row::EMPTY),
            ids: [Ids::FRESH; HASHED],
            sent: [0; HASHED],
        }
    }
}

/// Memory on the heap, each table a boxed slice sized when it is made, over
/// the packet pool `K`. It is the user's side of the engine: built with the
/// allocator once, before the engine runs, and not part of the translated
/// code.
#[cfg(not(fictionet_model))]
#[derive(Debug)]
pub struct Heap<K>(PhantomData<K>);

#[cfg(not(fictionet_model))]
impl<K: Packets> Memory for Heap<K> {
    type Packet = K::Packet;
    type Packets = K;
    type Up = alloc::boxed::Box<[Option<Owed<K::Packet>>]>;
    type Down = alloc::boxed::Box<[Option<Downward<K::Packet>>]>;
    type Reassemblies = alloc::boxed::Box<[Row<Reassembly>]>;
    type Fragments = alloc::boxed::Box<[Row<Fragment<K::Packet>>]>;
    type Routes = alloc::boxed::Box<[Row<Route>]>;
    type Paths = alloc::boxed::Box<[Row<PathMtu>]>;
    type Failed = alloc::boxed::Box<[Row<Address>]>;
    type Ids = alloc::boxed::Box<[Ids]>;
    type Sent = alloc::boxed::Box<[u64]>;
    type Buckets = alloc::boxed::Box<[usize]>;
}

#[cfg(not(fictionet_model))]
impl<K: Packets> Heap<K> {
    /// The tables, every row empty, over the packet pool `packets`: `rows`
    /// rows for each queue, the reassemblies, the route cache, the paths and
    /// the failed gateways, `fragments` fragment rows, and `hashed` (a power
    /// of two) hash buckets of each index, Identification buckets and sent
    /// stamps.
    pub fn tables(packets: K, rows: usize, fragments: usize, hashed: usize) -> Tables<Self> {
        fn rows_of<T>(n: usize, f: impl Fn() -> T) -> alloc::boxed::Box<[T]> {
            (0..n).map(|_| f()).collect()
        }
        Tables {
            packets,
            up: rows_of(rows, || None),
            down: rows_of(rows, || None),
            reassemblies: rows_of(rows, || Row::EMPTY),
            reassembly_buckets: rows_of(hashed, || 0),
            fragments: rows_of(fragments, || Row::EMPTY),
            routes: rows_of(rows, || Row::EMPTY),
            route_buckets: rows_of(hashed, || 0),
            paths: rows_of(rows, || Row::EMPTY),
            path_buckets: rows_of(hashed, || 0),
            failed: rows_of(rows, || Row::EMPTY),
            ids: rows_of(hashed, || Ids::FRESH),
            sent: rows_of(hashed, || 0),
        }
    }
}
