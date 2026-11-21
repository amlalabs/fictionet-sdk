//! The socket layer's memory on the heap: its pools and its table of links
//! as boxed slices, sized when the layer is made.

use alloc::boxed::Box;
use alloc::vec;
use core::marker::PhantomData;

use fictionet_core::pool::{FreeList, Slot};
use fictionet_engine_sockets::{Endpoint, HeldOf, Link, Memory, RecordOf, Sockets};

/// The socket layer's [`Memory`] on the heap.
///
/// The parameters are the interface's types, in [`Memory`]'s order: endpoint, socket pair, buffer,
/// SEND's octets, SEND's other parameters, a connection's settings,
/// STATUS's answer, TCP's reports,
/// TCP's errors, a UDP datagram's octets, the ICMP message type.
#[allow(
    clippy::type_complexity,
    reason = "A marker of the interface's eleven types; it holds no value of any."
)]
pub struct Heap<E, P, F, B, X, T, I, G, C, D, N>(PhantomData<(E, P, F, B, X, T, I, G, C, D, N)>);

impl<E: Endpoint + Copy, P: Clone, F, B, X, T, I, G, C, D, N> Memory
    for Heap<E, P, F, B, X, T, I, G, C, D, N>
{
    type Endpoint = E;
    type Peer = P;
    type Buffer = F;
    type Octets = B;
    type Params = X;
    type Settings = T;
    type Info = I;
    type Report = G;
    type Error = C;
    type Datagram = D;
    type Message = N;
    type Records = FreeList<RecordOf<Self>, Box<[Slot<RecordOf<Self>>]>>;
    type Held = FreeList<HeldOf<Self>, Box<[Slot<HeldOf<Self>>]>>;
    type Links = Box<[Link]>;
}

/// A socket layer on the heap.
///
/// It has room for `records` records and `held` things held for
/// connections not yet accepted. Its table of links is
/// `links` long: as long as the longer of `records` and TCP's pool of slots.
#[must_use]
#[allow(
    clippy::type_complexity,
    reason = "The layer's memory names each of the interface's eleven types."
)]
pub fn sockets<E: Endpoint + Copy, P: Clone, F, B, X, T, I, G, C, D, N>(
    records: usize,
    held: usize,
    links: usize,
) -> Sockets<Heap<E, P, F, B, X, T, I, G, C, D, N>> {
    Sockets::new(
        crate::pool(records),
        crate::pool(held),
        vec![Link::EMPTY; links].into_boxed_slice(),
    )
}
