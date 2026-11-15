//! The kinds of side.
//!
//! A side is where two machines meet. Its kind fixes the type of what
//! crosses it in each direction, and makes one promise. A machine names the
//! kind it needs below and the kind it gives above. A proof of a machine
//! reads: if what is below keeps its kind's promise, then what I give above
//! keeps mine.

use core::fmt::Debug;
use core::marker::PhantomData;

use fictionet_buf::Fork;

use crate::machine::Never;
use crate::mem::{AccountId, Buffer, Mem, View};

/// Something that crosses a side and may hold buffers. When it crosses
/// from one account to another, which happens only at the edge of an
/// `Each` child, its buffers are charged to the account that now holds
/// them. A machine never does this itself.
pub trait Held {
    /// Moves the charge of every buffer this holds to `to`. False, with
    /// nothing changed, when that account has no room.
    fn hand(&self, mem: &mut Mem<'_>, to: AccountId) -> bool;
}

impl Held for Buffer {
    fn hand(&self, mem: &mut Mem<'_>, to: AccountId) -> bool {
        mem.adopt(self, to)
    }
}

impl Held for Never {
    fn hand(&self, _mem: &mut Mem<'_>, _to: AccountId) -> bool {
        match *self {}
    }
}

/// Values that hold no buffer.
macro_rules! holds_nothing {
    ($($plain:ty),*) => {$(
        impl Held for $plain {
            fn hand(&self, _mem: &mut Mem<'_>, _to: AccountId) -> bool {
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

/// What a side carries.
pub trait Kind {
    /// What crosses the side going up, with the facts of type `F` that
    /// travel up among the data, in order.
    type Up<F>: Held;
    /// What crosses the side going down.
    type Down: Held;
    /// What a pull on this side can name. A plain side has nothing to name
    /// and uses [`Never`]. A [`Keyed`] side names one key.
    type Key: Copy + Ord + Debug + Fork;
    /// True when what crosses is lent, not handed over: the giver keeps the
    /// bytes, the taker says how many it used, and the rest stays in the
    /// giver.
    const LENT: bool;
    /// The fact in something going up, when it is one.
    fn fact<F>(up: &Self::Up<F>) -> Option<&F>;
}

/// A kind whose promise allows loss. What is not taken on such a side may
/// be given back to the memory and counted.
pub trait Lossy: Kind {
    /// Gives back the memory of something going up that will not be
    /// delivered.
    fn discard<F>(up: Self::Up<F>, mem: &mut Mem<'_>);
}

/// One thing going up a plain side: a piece of data, or a fact about what
/// the giver saw. Facts keep their place among the data.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Fork)]
pub enum Rise<T, F> {
    /// Data of the side's kind.
    Item(T),
    /// A fact. A fact is always taken, whatever the taker said it takes.
    Fact(F),
}

impl<T: Held, F> Held for Rise<T, F> {
    fn hand(&self, mem: &mut Mem<'_>, to: AccountId) -> bool {
        match self {
            Rise::Item(item) => item.hand(mem, to),
            Rise::Fact(_) => true,
        }
    }
}

/// Whole link frames.
///
/// Promise: every frame given is a frame that was taken, whole. Frames may
/// be lost. With `sent` the sequence taken on one end and `got` the
/// sequence given on the other, every element of `got` is an element of
/// `sent`.
#[derive(Clone, Copy, Debug)]
pub struct Frames;

impl Kind for Frames {
    type Up<F> = Rise<Buffer, F>;
    type Down = Buffer;
    type Key = Never;
    const LENT: bool = false;
    fn fact<F>(up: &Self::Up<F>) -> Option<&F> {
        match up {
            Rise::Fact(fact) => Some(fact),
            Rise::Item(_) => None,
        }
    }
}

impl Lossy for Frames {
    fn discard<F>(up: Self::Up<F>, mem: &mut Mem<'_>) {
        if let Rise::Item(frame) = up {
            mem.free(frame);
        }
    }
}

/// A whole message with the address it came from or goes to.
#[derive(Debug, PartialEq, Eq, Fork)]
pub struct Datagram<Addr> {
    /// The other end.
    pub addr: Addr,
    /// The message.
    pub data: Buffer,
}

impl<Addr> Held for Datagram<Addr> {
    fn hand(&self, mem: &mut Mem<'_>, to: AccountId) -> bool {
        self.data.hand(mem, to)
    }
}

/// Whole messages with an address.
///
/// Promise: every datagram given is a datagram that was taken, whole and
/// with its address. Datagrams may be lost, repeated, or given in any
/// order. With `sent` and `got` as for [`Frames`], every element of `got`
/// is an element of `sent`, and nothing more is promised.
#[derive(Clone, Copy, Debug)]
pub struct Datagrams<Addr>(PhantomData<Addr>);

impl<Addr> Kind for Datagrams<Addr> {
    type Up<F> = Rise<Datagram<Addr>, F>;
    type Down = Datagram<Addr>;
    type Key = Never;
    const LENT: bool = false;
    fn fact<F>(up: &Self::Up<F>) -> Option<&F> {
        match up {
            Rise::Fact(fact) => Some(fact),
            Rise::Item(_) => None,
        }
    }
}

impl<Addr> Lossy for Datagrams<Addr> {
    fn discard<F>(up: Self::Up<F>, mem: &mut Mem<'_>) {
        if let Rise::Item(datagram) = up {
            mem.free(datagram.data);
        }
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
    fn hand(&self, _mem: &mut Mem<'_>, _to: AccountId) -> bool {
        true
    }
}

/// Bytes in order.
///
/// Promise: the bytes used by the taker, joined in the order they were
/// used, are a prefix of the bytes the far end wrote, each byte once. After
/// [`Bytes::End`] the two are equal. After `End` or [`Bytes::Reset`]
/// nothing more is given.
///
/// The side is lent ([`Kind::LENT`]): a taker that uses only part of what
/// it was lent leaves the rest in the giver.
#[derive(Clone, Copy, Debug)]
pub struct Stream;

impl Kind for Stream {
    type Up<F> = Rise<Bytes, F>;
    type Down = Bytes;
    type Key = Never;
    const LENT: bool = true;
    fn fact<F>(up: &Self::Up<F>) -> Option<&F> {
        match up {
            Rise::Fact(fact) => Some(fact),
            Rise::Item(_) => None,
        }
    }
}

/// Whole typed requests going up and whole typed replies going down.
///
/// Promise: in each direction, the sequence given equals the sequence
/// taken: in order, each once, none lost.
///
/// `Messages<Never, Never>` is a side nothing can cross: the upper side of
/// a machine with nothing above it.
#[derive(Clone, Copy, Debug)]
pub struct Messages<In, Out>(PhantomData<(In, Out)>);

impl<In: Held, Out: Held> Kind for Messages<In, Out> {
    type Up<F> = Rise<In, F>;
    type Down = Out;
    type Key = Never;
    const LENT: bool = false;
    fn fact<F>(up: &Self::Up<F>) -> Option<&F> {
        match up {
            Rise::Fact(fact) => Some(fact),
            Rise::Item(_) => None,
        }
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
    Item(K, T),
    /// The key's line is empty.
    Dry(K),
}

impl<K, T: Held> Held for Told<K, T> {
    fn hand(&self, mem: &mut Mem<'_>, to: AccountId) -> bool {
        match self {
            Told::Item(_, item) => item.hand(mem, to),
            Told::Ready(_) | Told::Dry(_) => true,
        }
    }
}

/// One side of kind `S` for each key: the streams of a connection, the
/// replies of each request.
///
/// Promise: for each key, the `Item`s given for it keep the promise of
/// `S`. Keys do not wait for each other: a key that is not pulled keeps
/// its line in the giver and the other keys carry on.
#[derive(Clone, Copy, Debug)]
pub struct Keyed<K, S>(PhantomData<(K, S)>);

impl<K: Copy + Ord + Debug + Fork, S: Kind> Kind for Keyed<K, S> {
    type Up<F> = Told<K, S::Up<F>>;
    type Down = Told<K, S::Down>;
    type Key = K;
    const LENT: bool = S::LENT;
    fn fact<F>(up: &Self::Up<F>) -> Option<&F> {
        match up {
            Told::Item(_, inner) => S::fact(inner),
            Told::Ready(_) | Told::Dry(_) => None,
        }
    }
}
