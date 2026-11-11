extern crate alloc;

use alloc::vec::Vec;

/// Bytes that lie in pieces, read in order as if they were joined, and
/// borrowed where they lie: a block kept in segments, or one slice. A
/// reader moves past what it takes ([`split_to`](Self::split_to)), and
/// what it takes is bytes in pieces too.
#[derive(Clone, Copy)]
pub struct Pieces<'a> {
    /// The unread part of the piece being read.
    first: &'a [u8],
    /// The pieces after it.
    rest: &'a [Vec<u8>],
    /// The bytes in view: the first this many of `first` and `rest`.
    len: usize,
}

impl<'a> Pieces<'a> {
    /// Every byte of `pieces`, in order.
    pub fn new(pieces: &'a [Vec<u8>]) -> Pieces<'a> {
        Pieces {
            first: &[],
            rest: pieces,
            len: pieces.iter().map(Vec::len).sum(),
        }
    }

    /// How many bytes.
    pub fn len(&self) -> usize {
        self.len
    }

    /// Whether there are none.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The bytes in the pieces they lie in, in order, with no empty piece.
    pub fn slices(&self) -> impl Iterator<Item = &'a [u8]> + use<'a> {
        let mut left = self.len;
        core::iter::once(self.first)
            .chain(self.rest.iter().map(Vec::as_slice))
            .map_while(move |piece| {
                (left > 0).then(|| {
                    let here = &piece[..piece.len().min(left)];
                    left -= here.len();
                    here
                })
            })
            .filter(|here| !here.is_empty())
    }

    /// The bytes, one at a time.
    pub fn bytes(&self) -> impl Iterator<Item = &'a u8> + use<'a> {
        self.slices().flatten()
    }

    /// The first byte, if there is one.
    pub fn peek(&self) -> Option<u8> {
        self.bytes().next().copied()
    }

    /// Takes the first `len` bytes, wherever they lie, and moves past
    /// them. `None`, moving nothing, if there are fewer.
    pub fn split_to(&mut self, len: usize) -> Option<Pieces<'a>> {
        if len > self.len {
            return None;
        }
        let taken = Pieces { len, ..*self };
        let mut left = len;
        while left > self.first.len() {
            left -= self.first.len();
            let (next, rest) = self
                .rest
                .split_first()
                .expect("the pieces hold the bytes in view");
            self.first = next;
            self.rest = rest;
        }
        self.first = &self.first[left..];
        self.len -= len;
        Some(taken)
    }
}

impl<'a> From<&'a [u8]> for Pieces<'a> {
    fn from(bytes: &'a [u8]) -> Self {
        Pieces {
            first: bytes,
            rest: &[],
            len: bytes.len(),
        }
    }
}

impl<'a> From<&'a Vec<u8>> for Pieces<'a> {
    fn from(bytes: &'a Vec<u8>) -> Self {
        Self::from(&bytes[..])
    }
}

impl<'a, const N: usize> From<&'a [u8; N]> for Pieces<'a> {
    fn from(bytes: &'a [u8; N]) -> Self {
        Self::from(&bytes[..])
    }
}

impl PartialEq for Pieces<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len && self.bytes().eq(other.bytes())
    }
}

impl Eq for Pieces<'_> {}

impl core::fmt::Debug for Pieces<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_list().entries(self.bytes()).finish()
    }
}

/// Where a unit that arrives in pieces is kept until it is whole, and read
/// where its bytes lie ([`Pieces`]): a plain vector, or segments whose
/// growth is paid for before it allocates, such as a layer's
/// [`ChargedSegments`](fictionet::stdlib::layer::ChargedSegments).
pub trait Assembly {
    /// Appends `bytes`. `false`, holding no more bytes, if the storage has
    /// no room for them or they would pass [`most`](Self::most).
    fn append(&mut self, bytes: &[u8]) -> bool;
    /// The bytes held, in order.
    fn pieces(&self) -> Pieces<'_>;
    /// How many bytes are held.
    fn len(&self) -> usize;
    /// Whether no bytes are held.
    fn is_empty(&self) -> bool {
        self.len() == 0
    }
    /// Forgets every byte, keeping the room [`keep`](Self::keep) asked for.
    fn clear(&mut self);
    /// Room for `floor` bytes, made now if nothing is held, and kept by
    /// [`clear`](Self::clear) from now on. `false`, keeping none, if there
    /// is no room for it.
    fn keep(&mut self, floor: usize) -> bool;
    /// The most bytes it holds.
    fn most(&self) -> usize;
    /// The bytes it has allocated.
    fn allocated(&self) -> usize;
    /// The most it allocates while it holds at most `held` bytes.
    fn most_allocated(&self, held: usize) -> usize;
}

/// Assembly that asks only the allocator. A vector grows to at most twice
/// what it holds, and keeps its capacity when it is cleared.
impl Assembly for Vec<u8> {
    fn append(&mut self, bytes: &[u8]) -> bool {
        self.extend_from_slice(bytes);
        true
    }
    fn pieces(&self) -> Pieces<'_> {
        Pieces::from(self)
    }
    fn len(&self) -> usize {
        Vec::len(self)
    }
    fn clear(&mut self) {
        Vec::clear(self);
    }
    fn keep(&mut self, floor: usize) -> bool {
        self.try_reserve_exact(floor).is_ok()
    }
    fn most(&self) -> usize {
        usize::MAX
    }
    fn allocated(&self) -> usize {
        self.capacity()
    }
    fn most_allocated(&self, held: usize) -> usize {
        held.saturating_mul(2)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Bytes in pieces split at every point give the bytes the joined
    /// slice has on each side, empty pieces and all.
    #[test]
    fn a_split_reads_across_pieces_as_one_slice() {
        let pieces = [b"ab".to_vec(), Vec::new(), b"cde".to_vec(), b"f".to_vec()];
        let joined = pieces.concat();
        for at in 0..=joined.len() {
            let mut rest = Pieces::new(&pieces);
            let taken = rest.split_to(at).unwrap();
            assert_eq!(taken, Pieces::from(&joined[..at]));
            assert_eq!(rest, Pieces::from(&joined[at..]));
            assert_eq!(rest.peek(), joined.get(at).copied());
            assert!(rest.slices().all(|piece| !piece.is_empty()));
        }
        assert!(Pieces::new(&pieces).split_to(joined.len() + 1).is_none());
    }
}
