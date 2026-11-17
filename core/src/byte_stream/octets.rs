//! Octets as they cross a byte-stream port: a range of a buffer the world
//! made, or a few octets held in the item itself.

use crate::{Piece, Source};

/// The most octets a `Short` holds.
pub const SHORT: usize = 64;

/// At most `SHORT` octets, held in place. A machine with no buffer of its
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
    pub fn new() -> Self {
        Self {
            len: 0,
            octets: [0; SHORT],
        }
    }

    /// How many octets it holds.
    pub fn len(&self) -> usize {
        self.len
    }

    /// Whether it holds none.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The octets held.
    pub fn bytes(&self) -> &[u8] {
        match self.octets.get(..self.len) {
            Some(bytes) => bytes,
            None => &[],
        }
    }

    /// All `SHORT` places, to write into before `keep` says how many count.
    pub fn room(&mut self) -> &mut [u8] {
        &mut self.octets
    }

    /// Says the first `len` places hold octets; at most `SHORT`.
    pub fn keep(&mut self, len: usize) {
        self.len = if len < SHORT { len } else { SHORT };
    }

    /// The octets from `start` up to `end`, as their own `Short`.
    fn part(&self, start: usize, end: usize) -> Short {
        let mut out = Short::new();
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
    Range(Piece<B>),
    Short(Short),
}

impl<B: AsRef<[u8]>> Octets<B> {
    /// All of `bytes`.
    pub fn new(bytes: B) -> Self {
        Octets::Range(Piece::new(bytes))
    }

    /// How many octets.
    pub fn len(&self) -> usize {
        match self {
            Octets::Range(whole) => whole.len(),
            Octets::Short(short) => short.len(),
        }
    }

    /// Whether there are none.
    pub fn is_empty(&self) -> bool {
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
            Octets::Range(whole) => whole.buffer().as_ref().len(),
            Octets::Short(_) => 0,
        }
    }

    /// The octets.
    pub fn bytes(&self) -> &[u8] {
        match self {
            Octets::Range(whole) => whole.as_ref(),
            Octets::Short(short) => short.bytes(),
        }
    }
}

impl<B: AsRef<[u8]> + Clone> Octets<B> {
    /// The octets from `start` up to `end` of these, sharing the buffer.
    pub fn part(&self, start: usize, end: usize) -> Octets<B> {
        match self {
            Octets::Range(whole) => {
                let mut range = whole.clone();
                Source::<u8>::skip(&mut range, start);
                let length = if start < end { end - start } else { 0 };
                range.truncate(length);
                Octets::Range(range)
            }
            Octets::Short(short) => Octets::Short(short.part(start, end)),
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
    fn inline_octets_need_only_the_items_fixed_storage() {
        let mut bytes = Short::new();
        bytes.room()[0] = 7;
        bytes.keep(1);
        let one: Octets<Rc<[u8]>> = Octets::Short(bytes);
        assert_eq!(one.bytes(), &[7]);
        assert_eq!(one.backing_len(), 0);
    }
}
