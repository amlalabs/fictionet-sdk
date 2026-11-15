//! Values transferred across machine sides. Their producing and consuming
//! machines state and prove the delivery contract.

use core::convert::Infallible;

use fictionet_derive::Fork;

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

impl Lossy for Infallible {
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

/// One thing crossing a keyed side.
///
/// The giver keeps a line per key. It says once, with `Ready`, that a
/// key's line has something. A taker that takes by key
/// ([`Takes::Key`](crate::Takes::Key)) then pulls that key by name
/// whenever it can take for it, and gets `Item` until the line is empty
/// and it gets `Dry`. After `Dry` the giver says `Ready` again when the
/// line next has something. A taker told `Ready` owes the giver those
/// pulls: until it has heard `Dry` it is not told again.
///
/// A taker that takes the next thing of any key
/// ([`Takes::Next`](crate::Takes::Next)) is given `Item` with the key the
/// giver chose, and needs no `Ready`.
///
/// `Ready`, and a fact at the head of a key's line, are always taken.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Fork)]
pub enum Told<K, T> {
    /// The key's line has something. A key not seen before is opened.
    Ready(K),
    /// The next thing of the key's line.
    Item(K, #[fork] T),
    /// The key's line is empty.
    Dry(K),
}

impl<K, T: Lossy> Lossy for Told<K, T> {
    fn discard(self, mem: &mut Mem) {
        if let Told::Item(_, item) = self {
            item.discard(mem);
        }
    }
}
