//! All of a connection's memory, as one type: [`Memory`], whose
//! associated types are every place the connection keeps something, and
//! [`Parts`], one value of each, which the caller hands to
//! `TcpConnection::new` and gets back from `TcpConnection::into_parts`.
//!
//! The connection allocates nothing. The packet type and the network's
//! packet pool are the caller's (`fictionet_core::pool`): a received
//! segment's text stays in the packet it came in, read in place, and a
//! segment that must own its text takes one packet from the pool. The
//! receive and send buffers come with the OPEN that brings them. The
//! queues and bitmaps are slices of the caller's memory, so one
//! connection's code serves any sizes.
//!
//! Two memories are ready-made: [`Fixed`], every place an array of a size
//! fixed by its type, and `Heap`, every place a boxed slice sized when it
//! is made. A user may write their own [`Memory`] instead, on any slices.

use core::marker::PhantomData;

use fictionet_core::pool::{Packet, Packets};

use crate::rules::Raw;
use crate::send::Sent;
use crate::types::{ToIp, ToUser};

/// Every place one connection keeps something, as one type.
pub trait Memory {
    /// The packet handle of the network's packet pool.
    type Packet: Packet;
    /// The network's packet pool, as the connection takes packets from it.
    type Packets: Packets<Packet = Self::Packet>;
    /// A receive or send buffer, which an OPEN hands over.
    type Buffer: AsRef<[u8]> + AsMut<[u8]>;
    /// A bitmap's words: one bit for each octet of the receive buffer held
    /// above a gap, or of the send buffer the peer's SACK blocks cover.
    type Bitmap: AsRef<[u64]> + AsMut<[u64]>;
    /// The retransmission queue's entries.
    type Sent: AsRef<[Sent]> + AsMut<[Sent]>;
    /// The requests queued for IP.
    type Ip: AsRef<[Option<ToIp<Self::Packet>>]> + AsMut<[Option<ToIp<Self::Packet>>]>;
    /// The notices queued for the application.
    type User: AsRef<[Option<ToUser<Self::Buffer>>]> + AsMut<[Option<ToUser<Self::Buffer>>]>;
    /// The segments a reception batch defers.
    type Deferred: AsRef<[Option<Raw<Self::Packet>>]> + AsMut<[Option<Raw<Self::Packet>>]>;
}

/// One connection's memory besides its buffers: a value of each place
/// [`Memory`] names.
pub struct Parts<M: Memory> {
    /// The network's packet pool.
    pub packets: M::Packets,
    /// The bitmap of the receive buffer's held octets: a word covers 64
    /// octets.
    pub held: M::Bitmap,
    /// The bitmap of the send buffer's octets the peer's SACK blocks
    /// cover: a word covers 64 octets, less two over the whole buffer.
    pub board: M::Bitmap,
    /// The retransmission queue's places.
    pub sent: M::Sent,
    /// The places of requests for IP.
    pub ip: M::Ip,
    /// The places of notices for the application.
    pub user: M::User,
    /// The places of deferred segments.
    pub deferred: M::Deferred,
}

/// A memory of arrays: `SENT` retransmission entries, `IPQ` requests for
/// IP, `USERQ` notices, `DEFER` deferred segments and `WORDS` words in
/// each bitmap, with the pool `K` and buffers `F`.
pub struct Fixed<
    K,
    F,
    const SENT: usize,
    const IPQ: usize,
    const USERQ: usize,
    const DEFER: usize,
    const WORDS: usize,
>(PhantomData<(K, F)>);

impl<
    K: Packets,
    F: AsRef<[u8]> + AsMut<[u8]>,
    const SENT: usize,
    const IPQ: usize,
    const USERQ: usize,
    const DEFER: usize,
    const WORDS: usize,
> Memory for Fixed<K, F, SENT, IPQ, USERQ, DEFER, WORDS>
{
    type Packet = K::Packet;
    type Packets = K;
    type Buffer = F;
    type Bitmap = [u64; WORDS];
    type Sent = [Sent; SENT];
    type Ip = [Option<ToIp<K::Packet>>; IPQ];
    type User = [Option<ToUser<F>>; USERQ];
    type Deferred = [Option<Raw<K::Packet>>; DEFER];
}

impl<
    K: Packets,
    F: AsRef<[u8]> + AsMut<[u8]>,
    const SENT: usize,
    const IPQ: usize,
    const USERQ: usize,
    const DEFER: usize,
    const WORDS: usize,
> Fixed<K, F, SENT, IPQ, USERQ, DEFER, WORDS>
{
    /// One connection's memory, every place empty, on the pool `packets`.
    pub fn parts(packets: K) -> Parts<Self> {
        Parts {
            packets,
            held: [0; WORDS],
            board: [0; WORDS],
            sent: [Sent::EMPTY; SENT],
            ip: core::array::from_fn(|_| None),
            user: core::array::from_fn(|_| None),
            deferred: core::array::from_fn(|_| None),
        }
    }
}

/// A memory on the heap, every place a boxed slice sized when it is made,
/// with the pool `K` and buffers `F`. It is the user's side of the engine:
/// built with the allocator once, before the connection runs, and not part
/// of the translated code.
#[cfg(not(fictionet_model))]
pub struct Heap<K, F>(PhantomData<(K, F)>);

#[cfg(not(fictionet_model))]
impl<K: Packets, F: AsRef<[u8]> + AsMut<[u8]>> Memory for Heap<K, F> {
    type Packet = K::Packet;
    type Packets = K;
    type Buffer = F;
    type Bitmap = alloc::boxed::Box<[u64]>;
    type Sent = alloc::boxed::Box<[Sent]>;
    type Ip = alloc::boxed::Box<[Option<ToIp<K::Packet>>]>;
    type User = alloc::boxed::Box<[Option<ToUser<F>>]>;
    type Deferred = alloc::boxed::Box<[Option<Raw<K::Packet>>]>;
}

#[cfg(not(fictionet_model))]
impl<K: Packets, F: AsRef<[u8]> + AsMut<[u8]>> Heap<K, F> {
    /// One connection's memory, every place empty, on the pool `packets`:
    /// `sent` retransmission entries, `ip` requests for IP, `user` notices,
    /// `deferred` deferred segments, and `words` words in each bitmap.
    pub fn parts(
        packets: K,
        sent: usize,
        ip: usize,
        user: usize,
        deferred: usize,
        words: usize,
    ) -> Parts<Self> {
        fn places<T>(n: usize, f: impl Fn() -> T) -> alloc::boxed::Box<[T]> {
            (0..n).map(|_| f()).collect()
        }
        Parts {
            packets,
            held: places(words, || 0),
            board: places(words, || 0),
            sent: places(sent, || Sent::EMPTY),
            ip: places(ip, || None),
            user: places(user, || None),
            deferred: places(deferred, || None),
        }
    }
}
