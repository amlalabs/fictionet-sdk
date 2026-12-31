//! The heap of a network on memory the program lends: blocks cut from it, one
//! after the other.

use core::alloc::Allocator;

use fictionet_block::{Block, Borrowed, Filling, Region, Table};
use fictionet_layer_ip::{
    Message, PMTU4_SLOTS, PMTU6_SLOTS, PathMtu4, Pmtu6, ROUTES, Route4, Route6, SLOTS, Slot,
};
use fictionet_layer_link::nd::{ADDRESSES6, DESTS6, Dest6, Neighbour6, Own};
use fictionet_layer_link::{Neighbour, OWED, Owed as OwedFrame, OwedUp};
use fictionet_layer_tcp::{Owed, Run};
use fictionet_layer_udp::Meta;
use fictionet_stack::sockets::{
    LayoutError, SocketConfig, SocketLayout, TcpBuffers, TcpEntry, TcpPlaces, UdpBuffers, UdpEntry,
    queue_sizes,
};

use super::heap::Heap;
use super::owned::{OwnedTcpRow, OwnedUdpRow};
use crate::net::Layout;

impl<'a> Heap<Borrowed<'a>> for Region<'a> {
    const LATER: bool = false;

    fn places<T: Clone>(&mut self, n: usize, value: T) -> Option<Block<T, Borrowed<'a>>> {
        Some(Filling::cut(n, self)?.repeat(value))
    }

    fn room<T>(&mut self, n: usize) -> Option<Filling<T, Borrowed<'a>>> {
        Filling::cut(n, self)
    }

    fn grow<T>(&mut self, _: &mut Table<T, Borrowed<'a>>, _: usize) -> bool {
        false
    }

    /// The octets stay cut off. A network that is refused leaves nothing in
    /// use, and the program can lend all of them again.
    fn give_back<T>(&mut self, held: T) {
        drop(held);
    }
}

/// `sum`, and the octets of `times` blocks of `places` values each.
const fn and<T, A: Allocator>(sum: Option<usize>, times: usize, places: usize) -> Option<usize> {
    match (sum, Filling::<T, A>::octets_for(places)) {
        (Some(sum), Some(one)) => match one.checked_mul(times) {
            Some(all) => sum.checked_add(all),
            None => None,
        },
        _ => None,
    }
}

/// How many octets are enough for the blocks [`owned_on`](super::owned_on)
/// asks a [`Heap<A>`](Heap) for with `cfg` and `need`, wherever they lie.
pub const fn octets<A: Allocator>(
    cfg: &SocketConfig<'_>,
    need: &Layout,
) -> Result<usize, LayoutError> {
    let SocketLayout { tcp, udp } = need.sockets;
    let sum = and::<Neighbour, A>(Some(0), 1, need.neighbors);
    let sum = and::<Neighbour6, A>(sum, 1, need.neighbors);
    let sum = and::<OwedUp, A>(sum, 1, need.link_notices);
    let sum = and::<[Own; ADDRESSES6], A>(sum, 1, 1);
    let sum = and::<[Dest6; DESTS6], A>(sum, 1, 1);
    let sum = and::<[OwedFrame; OWED], A>(sum, 1, 1);
    let sum = and::<u8, A>(sum, 1, need.reassembly);
    let sum = and::<Message, A>(sum, 1, need.messages);
    let sum = and::<u8, A>(sum, 1, need.message_bytes);
    let sum = and::<[Slot; SLOTS], A>(sum, 1, 1);
    let sum = and::<[Route4; ROUTES], A>(sum, 1, 1);
    let sum = and::<[Route6; ROUTES], A>(sum, 1, 1);
    let sum = and::<[PathMtu4; PMTU4_SLOTS], A>(sum, 1, 1);
    let sum = and::<[Pmtu6; PMTU6_SLOTS], A>(sum, 1, 1);
    let sum = and::<OwnedTcpRow<A>, A>(sum, 1, tcp);
    let sum = and::<Owed, A>(sum, 1, cfg.resets);
    let sum = and::<TcpEntry, A>(sum, 1, tcp);
    let sum = and::<OwnedUdpRow<A>, A>(sum, 1, udp);
    let sum = tcp_octets::<A>(sum, cfg.tcp);
    let sum = udp_octets::<A>(sum, cfg.udp);
    match and::<UdpEntry, A>(sum, 1, udp) {
        Some(octets) => Ok(octets),
        None => Err(LayoutError::Overflow),
    }
}

/// `sum`, and the octets that the TCP sockets of `groups` have.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "`at` is below the length of the groups"
)]
const fn tcp_octets<A: Allocator>(
    mut sum: Option<usize>,
    groups: &[(usize, TcpBuffers)],
) -> Option<usize> {
    let mut at = 0;
    while at < groups.len() {
        let (count, buffers) = groups[at];
        let row = TcpPlaces::of(&buffers);
        sum = and::<u8, A>(sum, count, row.receive);
        sum = and::<u8, A>(sum, count, row.send);
        sum = and::<Run, A>(sum, count, row.early);
        sum = and::<Run, A>(sum, count, row.scoreboard);
        sum = and::<Run, A>(sum, count, row.flights);
        at += 1;
    }
    sum
}

/// `sum`, and the octets that the UDP sockets of `groups` have.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "`at` is below the length of the groups"
)]
const fn udp_octets<A: Allocator>(
    mut sum: Option<usize>,
    groups: &[(usize, UdpBuffers)],
) -> Option<usize> {
    let mut at = 0;
    while at < groups.len() {
        let (count, buffers) = groups[at];
        let row = queue_sizes(&buffers);
        sum = and::<Meta, A>(sum, count, row.entries);
        sum = and::<Meta, A>(sum, count, row.entries);
        sum = and::<u8, A>(sum, count, row.payload_bytes);
        sum = and::<u8, A>(sum, count, row.payload_bytes);
        at += 1;
    }
    sum
}
