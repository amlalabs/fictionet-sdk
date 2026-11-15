//! The kinds of side.
//!
//! A side is where two machines meet. Its kind fixes the type of what
//! crosses it in each direction, and makes one promise. There are four
//! kinds: [`frames`], [`datagrams`], [`stream`] and [`messages`].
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
//!
//! Everything that crosses a side is handed over, never lent. The taker
//! owns what it was given: it keeps it, passes it on, cuts it with
//! [`Mem::split`] or gives it back to the memory. No byte is copied to be
//! kept.
//!
//! Handing a buffer over does not move its charge. A buffer stays charged
//! to the account it was taken for until a machine moves it with
//! [`Mem::adopt`].

use fictionet_derive::Fork;

use crate::machine::Never;
use crate::mem::{Buffer, Mem, Packet};

/// Something that can be given back to the memory instead of delivered.
/// The machine that does so counts it.
pub trait Lossy {
    /// Gives back the memory this holds. It will not be delivered.
    fn discard(self, mem: &mut Mem);
}

impl Lossy for Buffer {
    fn discard(self, mem: &mut Mem) {
        mem.free(self);
    }
}

impl<M> Lossy for Packet<M> {
    fn discard(self, mem: &mut Mem) {
        self.free(mem);
    }
}

impl Lossy for Never {
    fn discard(self, _mem: &mut Mem) {
        match self {}
    }
}

/// Values that hold no buffer.
macro_rules! holds_nothing {
    ($($plain:ty),*) => {$(
        impl Lossy for $plain {
            fn discard(self, _mem: &mut Mem) {}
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

impl<T: Lossy, F> Lossy for Rise<T, F> {
    fn discard(self, mem: &mut Mem) {
        if let Rise::Item(item) = self {
            item.discard(mem);
        }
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

impl<Addr> Lossy for Datagram<Addr> {
    fn discard(self, mem: &mut Mem) {
        mem.free(self.data);
    }
}

/// What a stream hands over: some bytes, or one of its two ends.
#[derive(Debug, PartialEq, Eq, Fork)]
pub enum Bytes {
    /// The next bytes of the stream, in a buffer the taker now owns. The
    /// giver cut it from its own buffers with [`Mem::split`], or handed a
    /// whole buffer over. A taker that uses only the first of the bytes
    /// keeps the rest: it is the one owner of what it has not used.
    Data(#[fork] Buffer),
    /// The stream ended in order. Nothing follows.
    End,
    /// The stream was cut. Nothing follows, and bytes may be missing.
    Reset,
}

impl Lossy for Bytes {
    fn discard(self, mem: &mut Mem) {
        if let Bytes::Data(data) = self {
            mem.free(data);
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
/// Promise: the bytes handed to the taker, joined in the order they were
/// handed, are a prefix of the bytes the far end wrote, each byte once.
/// After [`Bytes::End`](super::Bytes::End) the two are equal. After `End`
/// or [`Bytes::Reset`](super::Bytes::Reset) nothing more is given.
///
/// The bytes are handed over in buffers the taker owns. What the taker
/// has not used yet stays in the taker.
pub mod stream {
    use super::{Bytes, Rise};

    /// Bytes or an end going up, or a fact of type `F`.
    pub type Up<F> = Rise<Bytes, F>;
    /// Bytes or an end going down.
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
