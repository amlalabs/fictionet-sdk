//! All of a connection's memory, as one type: [`Memory`], whose
//! associated types are every place the connection keeps something, and
//! [`Parts`], one value of each, which the caller hands to
//! `TcpConnection::new` and gets back from `TcpConnection::into_parts`.
//!
//! The connection allocates nothing. The packet type and the network's
//! packet pool are the caller's (`fictionet_core::pool`): a received
//! segment's text stays in the packet it came in, read in place, and a
//! segment owed to IP takes one packet from the pool when it becomes owed,
//! which its text is written into when IP pulls it. The
//! receive and send buffers come with the OPEN that brings them. The
//! queues and bitmaps are slices of the caller's memory, so one
//! connection's code serves any sizes.
//!
//! The crate ships one memory, [`Fixed`], every place an array of a size
//! fixed by its type; `fictionet_heap::tcp::Heap` puts every place in a
//! boxed slice sized when it is made, so the engine never links `alloc`.
//! A user may write their own [`Memory`] instead, on any slices.

use core::marker::PhantomData;

use fictionet_core::pool::{Packet, Packets};

use crate::Event;
use crate::rules::Raw;
use crate::send::{Owed, Sent};

/// Every place one connection keeps something, as one type. It is `Sized`,
/// so its places can name the records of the connection's sides, which are
/// written in its own types (`Event<Self>`).
pub trait Memory: Sized {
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
    /// What is owed to IP, built into its requests when IP pulls them.
    type Ip: AsRef<[Option<Owed<Self::Packet>>]> + AsMut<[Option<Owed<Self::Packet>>]>;
    /// The events queued for the application.
    type User: AsRef<[Option<Event<Self>>]> + AsMut<[Option<Event<Self>>]>;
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
    /// The places of what is owed to IP.
    pub ip: M::Ip,
    /// The places of events for the application.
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
    type Ip = [Option<Owed<K::Packet>>; IPQ];
    type User = [Option<Event<Self>>; USERQ];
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
