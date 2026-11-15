//! The kinds of side.
//!
//! A side is where two machines meet. Its kind fixes the type of what
//! crosses it in each direction, and makes one promise. There are four
//! kinds, [`frames`], [`datagrams`], [`stream`] and [`messages`], and
//! [`keyed`] makes one side of a kind for each key.
//!
//! A kind is two type names, `Up` and `Down`. A machine names a kind by
//! using its two types for one of its sides:
//!
//! ```
//! # use fictionet_core::{messages, stream};
//! # struct Request; struct Reply; struct Fact;
//! type FromBelow = stream::Up<Fact>;
//! type ToBelow = stream::Down;
//! type FromAbove = messages::Down<Reply>;
//! type ToAbove = messages::Up<Request, Fact>;
//! ```
//!
//! Two machines compose when the types match, so a machine written against
//! a kind runs over anything that gives that kind. A proof of a machine
//! reads: if what is below keeps its kind's promise, then what I give
//! above keeps mine.
//!
//! Each promise is stated over two sequences. `sent` is what the giving
//! end was handed, in the order it was handed. `got` is what the taking
//! end took, in the order it took it.

use fictionet_derive::Fork;

use crate::machine::Never;
use crate::mem::{AccountId, Backing, Buffer, Mem, View};

/// Something that crosses a side.
///
/// It may hold buffers. When it crosses from one account to another, which
/// happens only at the edge of an `Each` child, its buffers are charged to
/// the account that now holds them. A machine never does this itself.
pub trait Held {
    /// True when the thing is lent, not handed over: the giver keeps the
    /// bytes, the taker says how many it used, and the rest stays in the
    /// giver.
    const LENT: bool = false;

    /// Moves the charge of every buffer this holds to `to`. False, with
    /// nothing changed, when that account has no room.
    fn hand<B: Backing>(&self, mem: &mut Mem<B>, to: AccountId) -> bool;
}

/// Something going up that may be a fact of type `F`.
pub trait Tells<F> {
    /// The fact, when this is one.
    fn fact(&self) -> Option<&F>;
}

/// Something going up a side whose promise allows loss. When it is not
/// taken it is given back to the memory, and the machine that did so
/// counts it.
pub trait Lossy: Held {
    /// Gives back the memory this holds. It will not be delivered.
    fn discard<B: Backing>(self, mem: &mut Mem<B>);
}

impl Held for Buffer {
    fn hand<B: Backing>(&self, mem: &mut Mem<B>, to: AccountId) -> bool {
        mem.adopt(self, to)
    }
}

impl Held for Never {
    fn hand<B: Backing>(&self, _mem: &mut Mem<B>, _to: AccountId) -> bool {
        match *self {}
    }
}

/// Values that hold no buffer.
macro_rules! holds_nothing {
    ($($plain:ty),*) => {$(
        impl Held for $plain {
            fn hand<B: Backing>(&self, _mem: &mut Mem<B>, _to: AccountId) -> bool {
                true
            }
        }
    )*};
}

holds_nothing!(
    (),
    bool,
    u8,
    u16,
    u32,
    u64,
    u128,
    usize,
    i8,
    i16,
    i32,
    i64,
    i128,
    isize
);

/// One thing going up a side: a piece of the side's data, or a fact about
/// what the giver saw. Facts keep their place among the data.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Fork)]
pub enum Rise<T, F> {
    /// Data of the side's kind.
    Item(#[fork] T),
    /// A fact. A fact is always taken, whatever the taker said it takes.
    Fact(F),
}

impl<T: Held, F> Held for Rise<T, F> {
    const LENT: bool = T::LENT;

    fn hand<B: Backing>(&self, mem: &mut Mem<B>, to: AccountId) -> bool {
        match self {
            Rise::Item(item) => item.hand(mem, to),
            Rise::Fact(_) => true,
        }
    }
}

impl<T, F> Tells<F> for Rise<T, F> {
    fn fact(&self) -> Option<&F> {
        match self {
            Rise::Fact(fact) => Some(fact),
            Rise::Item(_) => None,
        }
    }
}

impl<T: Lossy, F> Lossy for Rise<T, F> {
    fn discard<B: Backing>(self, mem: &mut Mem<B>) {
        if let Rise::Item(item) = self {
            item.discard(mem);
        }
    }
}

impl Lossy for Buffer {
    fn discard<B: Backing>(self, mem: &mut Mem<B>) {
        mem.free(self);
    }
}

/// A whole message with the address it came from or goes to.
#[derive(Debug, PartialEq, Eq, Fork)]
pub struct Datagram<Addr> {
    /// The other end.
    pub addr: Addr,
    #[fork]
    /// The message.
    pub data: Buffer,
}

impl<Addr> Held for Datagram<Addr> {
    fn hand<B: Backing>(&self, mem: &mut Mem<B>, to: AccountId) -> bool {
        self.data.hand(mem, to)
    }
}

impl<Addr> Lossy for Datagram<Addr> {
    fn discard<B: Backing>(self, mem: &mut Mem<B>) {
        mem.free(self.data);
    }
}

/// What a stream lends: some bytes, or one of its two ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Fork)]
pub enum Bytes {
    /// The next bytes of the stream, still held by the giver. The taker
    /// reads them through the memory and says how many it used. The view
    /// stays good until the giver hears that count.
    Lent(View),
    /// The stream ended in order. Nothing follows.
    End,
    /// The stream was cut. Nothing follows, and bytes may be missing.
    Reset,
}

/// Lent bytes stay with the giver, so nothing is charged to the taker.
impl Held for Bytes {
    const LENT: bool = true;

    fn hand<B: Backing>(&self, _mem: &mut Mem<B>, _to: AccountId) -> bool {
        true
    }
}

/// One thing crossing a keyed side.
///
/// The giver keeps a line per key. It says once, with `Ready`, that a key's
/// line has something. The taker then pulls that key by name whenever the
/// machine it keeps for the key takes, and gets `Item` until the line is
/// empty and it gets `Dry`. After `Dry` the giver says `Ready` again when
/// the line next has something.
///
/// `Ready`, and a fact at the head of a key's line, are pulled without a
/// name and are always taken.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Fork)]
pub enum Told<K, T> {
    /// The key's line has something. A key not seen before is opened.
    Ready(K),
    /// The next thing of the key's line.
    Item(K, #[fork] T),
    /// The key's line is empty.
    Dry(K),
}

impl<K, T: Held> Held for Told<K, T> {
    const LENT: bool = T::LENT;

    fn hand<B: Backing>(&self, mem: &mut Mem<B>, to: AccountId) -> bool {
        match self {
            Told::Item(_, item) => item.hand(mem, to),
            Told::Ready(_) | Told::Dry(_) => true,
        }
    }
}

impl<K, T: Tells<F>, F> Tells<F> for Told<K, T> {
    fn fact(&self) -> Option<&F> {
        match self {
            Told::Item(_, item) => item.fact(),
            Told::Ready(_) | Told::Dry(_) => None,
        }
    }
}

/// Whole link frames.
///
/// Promise: every frame given is a frame that was taken, whole. Frames may
/// be lost. Every element of `got` is an element of `sent`.
pub mod frames {
    use super::{Buffer, Rise};

    /// A frame going up, or a fact of type `F`.
    pub type Up<F> = Rise<Buffer, F>;
    /// A frame going down.
    pub type Down = Buffer;
}

/// Whole messages with an address.
///
/// Promise: every datagram given is a datagram that was taken, whole and
/// with its address. Datagrams may be lost, repeated, or given in any
/// order. Every element of `got` is an element of `sent`, and nothing more
/// is promised.
pub mod datagrams {
    use super::{Datagram, Rise};

    /// A datagram going up, or a fact of type `F`.
    pub type Up<Addr, F> = Rise<Datagram<Addr>, F>;
    /// A datagram going down.
    pub type Down<Addr> = Datagram<Addr>;
}

/// Bytes in order.
///
/// Promise: the bytes used by the taker, joined in the order they were
/// used, are a prefix of the bytes the far end wrote, each byte once.
/// After [`Bytes::End`](super::Bytes::End) the two are equal. After `End`
/// or [`Bytes::Reset`](super::Bytes::Reset) nothing more is given.
///
/// The side is lent: a taker that uses only part of what it was lent
/// leaves the rest in the giver.
pub mod stream {
    use super::{Bytes, Rise};

    /// Lent bytes or an end going up, or a fact of type `F`.
    pub type Up<F> = Rise<Bytes, F>;
    /// Lent bytes or an end going down.
    pub type Down = Bytes;
}

/// Whole typed requests going up and whole typed replies going down.
///
/// Promise: in each direction `got` is a prefix of `sent`: in order, each
/// once, none lost.
///
/// `messages::Up<Never, F>` and `messages::Down<Never>` are a side no data
/// can cross: the upper side of a machine with nothing above it.
pub mod messages {
    use super::Rise;

    /// A request going up, or a fact of type `F`.
    pub type Up<In, F> = Rise<In, F>;
    /// A reply going down.
    pub type Down<Out> = Out;
}

/// One side of another kind for each key: the streams of a connection,
/// the replies of each request. `keyed::Up<K, stream::Up<F>>` is the
/// upward half of a stream for each key `K`.
///
/// Promise: for each key, the `Item`s given for it keep the promise of the
/// kind inside. Keys do not wait for each other: a key that is not pulled
/// keeps its line in the giver and the other keys carry on.
pub mod keyed {
    use super::Told;

    /// What goes up for key `K`. `Inner` is the inner kind's `Up`.
    pub type Up<K, Inner> = Told<K, Inner>;
    /// What goes down for key `K`. `Inner` is the inner kind's `Down`.
    pub type Down<K, Inner> = Told<K, Inner>;
}
