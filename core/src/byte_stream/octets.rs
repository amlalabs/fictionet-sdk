//! Octets as they cross a byte-stream port: a range of a buffer the world
//! made, or a few octets held in the item itself.

use crate::{Piece, Source};

/// The most octets a `Short` holds.
pub const SHORT: usize = 64;

/// At most `SHORT` octets, held in place.
///
/// A machine with no buffer of its
/// own sends its short runs in these: HTTP/1 a chunk-size line, the CRLF
/// after a chunk, the last chunk, a 100 response and an error response.
#[derive(Clone, Copy)]
pub struct Short {
    len: usize,
    octets: [u8; SHORT],
}

impl Default for Short {
    fn default() -> Self {
        Self::new()
    }
}

impl Short {
    /// No octets.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            len: 0,
            octets: [0; SHORT],
        }
    }

    /// How many octets it holds.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Whether it holds none.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The octets held.
    #[must_use]
    pub fn bytes(&self) -> &[u8] {
        match self.octets.get(..self.len) {
            Some(bytes) => bytes,
            None => &[],
        }
    }

    /// All `SHORT` places, to write into before `keep` says how many count.
    pub const fn room(&mut self) -> &mut [u8] {
        &mut self.octets
    }

    /// Says the first `len` places hold octets; at most `SHORT`.
    pub const fn keep(&mut self, len: usize) {
        self.len = if len < SHORT { len } else { SHORT };
    }

    /// The octets from `start` up to `end`, as their own `Short`.
    fn part(&self, start: usize, end: usize) -> Self {
        let mut out = Self::new();
        let stop = if end < self.len { end } else { self.len };
        let mut from = start;
        let mut to = 0usize;
        while from < stop {
            let byte = match self.octets.get(from) {
                Some(byte) => *byte,
                None => 0,
            };
            if let Some(place) = out.octets.get_mut(to) {
                *place = byte;
            }
            from += 1;
            to += 1;
        }
        out.len = to;
        out
    }
}

/// Octets in an item: a range of a buffer `B`, or a `Short`. `B` is the
/// world's buffer handle, as in the UDP engine: cloning it gives a second
/// owner of the same octets and copies none.
#[derive(Clone)]
pub enum Octets<B> {
    /// A range of a buffer the world made, sharing that buffer.
    Range(Piece<B>),
    /// A few octets held in the item itself.
    Short(Short),
}

impl<B: AsRef<[u8]>> Octets<B> {
    /// All of `bytes`.
    pub fn new(bytes: B) -> Self {
        Self::Range(Piece::new(bytes))
    }

    /// How many octets.
    pub const fn len(&self) -> usize {
        match self {
            Self::Range(whole) => whole.len(),
            Self::Short(short) => short.len(),
        }
    }

    /// Whether there are none.
    pub const fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The bytes of backing storage this item keeps alive. A subrange
    /// keeps its whole buffer alive. Inline octets need no backing storage;
    /// their fixed array is part of the item itself.
    ///
    /// This measures the buffer exposed by `B`. The world's buffer contract
    /// must also bound allocation overhead and any storage hidden by `B`.
    pub fn backing_len(&self) -> usize {
        match self {
            Self::Range(whole) => whole.buffer().as_ref().len(),
            Self::Short(_) => 0,
        }
    }

    /// The octets.
    pub fn bytes(&self) -> &[u8] {
        match self {
            Self::Range(whole) => whole.as_ref(),
            Self::Short(short) => short.bytes(),
        }
    }

    /// Makes `len` the count of the octets held, keeping the octets: a
    /// range is put inside its buffer, a short value's count inside its
    /// places. Every value this API builds is already so.
    pub fn normalize_bounds(&mut self) {
        match self {
            Self::Range(whole) => whole.normalize_bounds(),
            Self::Short(short) => {
                let len = short.len();
                short.keep(len);
            }
        }
    }
}

impl<B: AsRef<[u8]> + Clone> Octets<B> {
    /// The octets from `start` up to `end` of these, sharing the buffer.
    #[must_use]
    pub fn part(&self, start: usize, end: usize) -> Self {
        match self {
            Self::Range(whole) => {
                let mut range = whole.clone();
                Source::<u8>::skip(&mut range, start);
                let length = if start < end { end - start } else { 0 };
                range.truncate(length);
                Self::Range(range)
            }
            Self::Short(short) => Self::Short(short.part(start, end)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::rc::Rc;

    #[test]
    fn a_small_range_keeps_the_whole_backing_buffer() {
        let buffer: Rc<[u8]> = Rc::from([7; 4096]);
        let all = Octets::new(buffer.clone());
        let one = all.part(2000, 2001);
        drop(all);
        assert_eq!(one.bytes(), &[7]);
        assert_eq!(one.len(), 1);
        assert_eq!(one.backing_len(), 4096);
        assert_eq!(Rc::strong_count(&buffer), 2);
        drop(one);
        assert_eq!(Rc::strong_count(&buffer), 1);
    }

    #[test]
    fn a_short_value_counts_at_most_its_places() {
        for len in [0, 1, SHORT, SHORT + 1, usize::MAX] {
            let mut short = Short::new();
            short.len = len;
            let mut held: Octets<Rc<[u8]>> = Octets::Short(short);
            held.normalize_bounds();
            assert_eq!(held.len(), len.min(SHORT));
            assert_eq!(held.len(), held.bytes().len());
        }
    }

    #[test]
    fn inline_octets_need_only_the_items_fixed_storage() {
        let mut bytes = Short::new();
        bytes.room()[0] = 7;
        bytes.keep(1);
        let one: Octets<Rc<[u8]>> = Octets::Short(bytes);
        assert_eq!(one.bytes(), &[7]);
        assert_eq!(one.backing_len(), 0);
    }
}
