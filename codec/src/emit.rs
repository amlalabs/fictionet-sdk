//! Emitters: state machines that fill the room they are given.
//!
//! An emitter is a struct that holds what is left to write. [`Emit::emit`]
//! gives it room. It writes as much as fits and says whether it has
//! finished. The room may be of any size, so a value can be written across
//! buffers. Each emitter here matches a parser in [`parse`](crate::parse):
//! what one writes, the other reads back.

use core::marker::PhantomData;

use crate::parse::{Endian, Seq};

/// An emitter. It holds what is left to write and fills the room it is
/// given.
pub trait Emit {
    /// Writes to the start of `out`. Gives the count of bytes written and
    /// whether everything has now been written. A finished emitter writes
    /// nothing more.
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool);
}

/// The room in `out` after its first `used` bytes.
#[inline]
pub fn room(out: &mut [u8], used: usize) -> &mut [u8] {
    let used = used.min(out.len());
    let (_, rest) = out.split_at_mut(used);
    rest
}

/// A number written in `N` bytes, from 1 to 8, in byte order `E`: the low
/// `N` bytes of the value.
#[derive(Debug)]
pub struct PutUint<const N: usize, E> {
    pub(crate) value: u64,
    pub(crate) at: u8,
    pub(crate) order: PhantomData<E>,
}

// Written out rather than derived: the translation has no definition of
// `clone` for `PhantomData`.
impl<const N: usize, E> Clone for PutUint<N, E> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<const N: usize, E> Copy for PutUint<N, E> {}

impl<const N: usize, E> PutUint<N, E> {
    const WIDTH: () = assert!(N >= 1 && N <= 8, "a number has 1 to 8 bytes");

    /// An emitter with all of the number left to write.
    pub const fn new(value: u64) -> Self {
        let () = Self::WIDTH;
        PutUint {
            value,
            at: 0,
            order: PhantomData,
        }
    }
}

impl<const N: usize, E: Endian> Emit for PutUint<N, E> {
    #[inline]
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let width = N.min(8) as u32;
        let mut written = 0usize;
        while written < out.len() && usize::from(self.at) < N {
            if let Some(slot) = out.get_mut(written) {
                *slot = E::byte(self.value, u32::from(self.at), width);
                self.at = self.at.saturating_add(1);
                written = written.saturating_add(1);
            }
        }
        (written, usize::from(self.at) >= N)
    }
}

/// Bytes that are borrowed until they are written.
#[derive(Clone, Copy, Debug)]
pub struct PutBytes<'a> {
    pub(crate) rest: &'a [u8],
}

impl<'a> PutBytes<'a> {
    /// An emitter with all of `bytes` left to write.
    pub const fn new(bytes: &'a [u8]) -> Self {
        PutBytes { rest: bytes }
    }
}

impl Emit for PutBytes<'_> {
    #[inline]
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let count = self.rest.len().min(out.len());
        let rest = self.rest;
        let now = match rest.get(..count) {
            Some(now) => now,
            None => return (0, rest.is_empty()),
        };
        let later = match rest.get(count..) {
            Some(later) => later,
            None => return (0, rest.is_empty()),
        };
        if let Some(to) = out.get_mut(..count) {
            to.copy_from_slice(now);
            self.rest = later;
        }
        (count, self.rest.is_empty())
    }
}

/// `N` bytes held in the emitter until they are written.
#[derive(Clone, Copy, Debug)]
pub struct PutArray<const N: usize> {
    pub(crate) bytes: [u8; N],
    pub(crate) at: usize,
}

impl<const N: usize> PutArray<N> {
    /// An emitter with all of `bytes` left to write.
    pub const fn new(bytes: [u8; N]) -> Self {
        PutArray { bytes, at: 0 }
    }
}

impl<const N: usize> Emit for PutArray<N> {
    #[inline]
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let at = self.at.min(N);
        let count = N.saturating_sub(at).min(out.len());
        let end = at.saturating_add(count);
        if let (Some(from), Some(to)) = (self.bytes.get(at..end), out.get_mut(..count)) {
            to.copy_from_slice(from);
        }
        self.at = end;
        (count, end >= N)
    }
}

/// A line holds its own delimiter, so it would read back as two lines.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HoldsDelimiter;

/// A line and then its delimiter `DELIM`.
#[derive(Clone, Copy, Debug)]
pub struct PutLine<'a, const DELIM: u8> {
    pub(crate) line: PutBytes<'a>,
    pub(crate) ended: bool,
}

impl<'a, const DELIM: u8> PutLine<'a, DELIM> {
    /// An emitter with all of `line` and its delimiter left to write. A
    /// line that holds the delimiter would read back as two lines, so it is
    /// refused.
    pub fn new(line: &'a [u8]) -> Result<Self, HoldsDelimiter> {
        if line.contains(&DELIM) {
            return Err(HoldsDelimiter);
        }
        Ok(PutLine {
            line: PutBytes::new(line),
            ended: false,
        })
    }
}

impl<const DELIM: u8> Emit for PutLine<'_, DELIM> {
    #[inline]
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let (written, done) = self.line.emit(out);
        if !done || self.ended {
            return (written, self.ended);
        }
        match room(out, written).get_mut(0) {
            Some(slot) => {
                *slot = DELIM;
                self.ended = true;
                (written.saturating_add(1), true)
            }
            None => (written, false),
        }
    }
}

impl<A: Emit, B: Emit> Emit for Seq<A, B> {
    #[inline]
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut written = 0;
        if !self.on_second {
            let (count, done) = self.first.emit(out);
            if !done {
                return (count, false);
            }
            written = count;
            self.on_second = true;
        }
        let (count, done) = self.second.emit(room(out, written));
        (written.saturating_add(count), done)
    }
}

/// One emitter after another, taken from an iterator: the emitter for a
/// list, which [`Repeat`](crate::parse::Repeat) reads back.
#[derive(Debug)]
pub struct Each<I: Iterator> {
    pub(crate) rest: I,
    pub(crate) now: Option<I::Item>,
}

// Written out rather than derived: the translation has no definition of
// `clone` for `Option`.
impl<I: Iterator + Clone> Clone for Each<I>
where
    I::Item: Clone,
{
    fn clone(&self) -> Self {
        Each {
            rest: self.rest.clone(),
            now: match &self.now {
                Some(item) => Some(item.clone()),
                None => None,
            },
        }
    }
}

impl<I: Iterator> Each<I>
where
    I::Item: Emit,
{
    /// An emitter with every item of `items` left to write.
    pub fn new(items: I) -> Self {
        Each {
            rest: items,
            now: None,
        }
    }
}

impl<I: Iterator> Emit for Each<I>
where
    I::Item: Emit,
{
    #[inline]
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut written = 0usize;
        let mut stopped = false;
        let mut finished = false;
        while !stopped {
            if self.now.is_none() {
                self.now = self.rest.next();
            }
            match &mut self.now {
                Some(emitter) => {
                    let (count, done) = emitter.emit(room(out, written));
                    written = written.saturating_add(count);
                    if done {
                        self.now = None;
                    } else {
                        stopped = true;
                    }
                }
                None => {
                    stopped = true;
                    finished = true;
                }
            }
        }
        (written, finished)
    }
}
