//! Parsers: state machines that are fed bytes.
//!
//! A parser is a struct. [`Parse::feed`] gives it the bytes there are. It
//! says how many it used and what it found. The input may be cut at any
//! byte: a number that spans two inputs is assembled in the parser's fields,
//! and payload that spans two inputs comes out once per input, as a
//! [`Span`] of that input. So a parser copies no payload and holds no input.
//!
//! Three rules hold for every parser here:
//!
//! - A `feed` with input uses at least one byte or gives an `Out`.
//! - However the input is cut, the same things come out, with payload
//!   spans cut where the input was.
//! - After the last `Out` of a value the parser is at its start again,
//!   ready for the next value.
//!
//! To read every value in an input, call `feed` again with the unused bytes
//! until no bytes are left and the last call gave nothing, or gave an `Out`
//! whose [`Found::last`] is true.

use core::marker::PhantomData;

use crate::error::Invalid;

/// A parser. Feed it the bytes there are. It says how many it used and what
/// it found.
pub trait Parse {
    /// What the parser finds. It borrows only the input of the call that
    /// gave it.
    type Out<'a>;

    /// Reads from the start of `input`. Gives the count of bytes used, and
    /// one thing found if those bytes completed one. After an error the
    /// parser is finished.
    fn feed<'a>(&mut self, input: &'a [u8]) -> Result<(usize, Option<Self::Out<'a>>), Invalid>;

    /// Says the input is over. It is an error inside a value.
    fn end(&mut self) -> Result<(), Invalid>;
}

/// Something a parser found. A parser built from parts asks it whether the
/// part is complete, to know when to move to the next part.
pub trait Found {
    /// Whether this is the last `Out` of its value.
    fn last(&self) -> bool;
}

macro_rules! whole {
    ($($ty:ty),*) => {$(
        impl Found for $ty {
            fn last(&self) -> bool {
                true
            }
        }
    )*};
}
whole!(u8, u16, u32, u64, u128, usize, Span, Line);

impl<const N: usize> Found for [u8; N] {
    fn last(&self) -> bool {
        true
    }
}

/// A run of bytes, as the positions of its first byte and of the byte after
/// its last. What the positions count from is said where the span is given.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    /// The position of the first byte.
    pub start: usize,
    /// The position after the last byte.
    pub end: usize,
}

impl Span {
    /// The span of no bytes at position zero.
    pub const EMPTY: Span = Span { start: 0, end: 0 };

    /// The count of bytes.
    pub const fn len(&self) -> usize {
        self.end.saturating_sub(self.start)
    }

    /// Whether the span has no bytes.
    pub const fn is_empty(&self) -> bool {
        self.end <= self.start
    }

    /// The bytes of the span in `bytes`, if all of them are there.
    pub fn of<'a>(&self, bytes: &'a [u8]) -> Option<&'a [u8]> {
        bytes.get(self.start..self.end)
    }

    /// The same span counted from a point `by` bytes earlier.
    pub fn shifted(self, by: usize) -> Result<Span, Invalid> {
        match (self.start.checked_add(by), self.end.checked_add(by)) {
            (Some(start), Some(end)) => Ok(Span { start, end }),
            _ => Err(Invalid("a message is too long to count")),
        }
    }
}

/// A byte order for numbers on the wire.
pub trait Endian {
    /// Adds the next wire byte to a number that has `have` bytes so far.
    fn push(so_far: u64, have: u32, byte: u8) -> u64;

    /// The number that `N` wire bytes hold, for `N` up to 8.
    fn whole<const N: usize>(bytes: &[u8; N]) -> u64;

    /// Wire byte `index` of a number written in `width` bytes.
    fn byte(value: u64, index: u32, width: u32) -> u8;
}

/// Big-endian: the most significant byte is first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Be;

/// Little-endian: the least significant byte is first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Le;

fn shifted_down(value: u64, bytes: u32) -> u8 {
    match value.checked_shr(bytes.saturating_mul(8)) {
        Some(low) => low as u8,
        None => 0,
    }
}

impl Endian for Be {
    #[inline]
    fn push(so_far: u64, _: u32, byte: u8) -> u64 {
        so_far << 8 | u64::from(byte)
    }

    #[inline]
    fn whole<const N: usize>(bytes: &[u8; N]) -> u64 {
        let mut wide = [0u8; 8];
        if let Some(low) = wide.get_mut(8usize.saturating_sub(N)..)
            && low.len() == N
        {
            low.copy_from_slice(bytes);
        }
        u64::from_be_bytes(wide)
    }

    #[inline]
    fn byte(value: u64, index: u32, width: u32) -> u8 {
        shifted_down(value, width.saturating_sub(index.saturating_add(1)))
    }
}

impl Endian for Le {
    #[inline]
    fn push(so_far: u64, have: u32, byte: u8) -> u64 {
        match u64::from(byte).checked_shl(have.saturating_mul(8)) {
            Some(placed) => so_far | placed,
            None => so_far,
        }
    }

    #[inline]
    fn whole<const N: usize>(bytes: &[u8; N]) -> u64 {
        let mut wide = [0u8; 8];
        if let Some(low) = wide.get_mut(..N) {
            low.copy_from_slice(bytes);
        }
        u64::from_le_bytes(wide)
    }

    #[inline]
    fn byte(value: u64, index: u32, _: u32) -> u8 {
        shifted_down(value, index)
    }
}

/// A number of `N` bytes, from 1 to 8, in byte order `E`, given out as a
/// `T`. A number cut across inputs is assembled here.
#[derive(Clone, Copy, Debug)]
pub struct Uint<const N: usize, E, T = u64> {
    pub(crate) so_far: u64,
    pub(crate) have: u8,
    pub(crate) kind: PhantomData<(E, T)>,
}

impl<const N: usize, E, T> Uint<N, E, T> {
    const WIDTH: () = assert!(N >= 1 && N <= 8, "a number has 1 to 8 bytes");

    /// A parser at the start of a number.
    pub const fn new() -> Self {
        let () = Self::WIDTH;
        Uint {
            so_far: 0,
            have: 0,
            kind: PhantomData,
        }
    }
}

impl<const N: usize, E, T> Default for Uint<N, E, T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize, E: Endian, T: TryFrom<u64>> Uint<N, E, T> {
    fn give(value: u64) -> Result<T, Invalid> {
        T::try_from(value).map_err(|_| Invalid("a number is too large for its type"))
    }
}

impl<const N: usize, E: Endian, T: TryFrom<u64>> Parse for Uint<N, E, T> {
    type Out<'a> = T;

    #[inline]
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Option<T>), Invalid> {
        if self.have == 0
            && let Some(whole) = input.first_chunk::<N>()
        {
            return Ok((N, Some(Self::give(E::whole(whole))?)));
        }
        let mut used = 0usize;
        for &byte in input {
            self.so_far = E::push(self.so_far, u32::from(self.have), byte);
            self.have = self.have.saturating_add(1);
            used = used.saturating_add(1);
            if usize::from(self.have) >= N {
                let value = self.so_far;
                *self = Self::new();
                return Ok((used, Some(Self::give(value)?)));
            }
        }
        Ok((used, None))
    }

    fn end(&mut self) -> Result<(), Invalid> {
        if self.have == 0 {
            Ok(())
        } else {
            Err(Invalid("the input ended inside a number"))
        }
    }
}

/// `N` bytes copied into an array, for short fixed fields such as an
/// address. Payload is read with [`Bytes`], which copies nothing.
#[derive(Clone, Copy, Debug)]
pub struct Array<const N: usize> {
    pub(crate) held: [u8; N],
    pub(crate) have: usize,
}

impl<const N: usize> Array<N> {
    /// A parser at the start of the bytes.
    pub const fn new() -> Self {
        Array {
            held: [0; N],
            have: 0,
        }
    }
}

impl<const N: usize> Default for Array<N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize> Parse for Array<N> {
    type Out<'a> = [u8; N];

    #[inline]
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Option<[u8; N]>), Invalid> {
        if self.have == 0
            && let Some(whole) = input.first_chunk::<N>()
        {
            return Ok((N, Some(*whole)));
        }
        // A cut field is short, so its bytes are placed one at a time.
        let mut used = 0usize;
        for &byte in input {
            let Some(slot) = self.held.get_mut(self.have) else {
                break;
            };
            *slot = byte;
            self.have = self.have.saturating_add(1);
            used = used.saturating_add(1);
        }
        if self.have >= N {
            self.have = 0;
            Ok((used, Some(self.held)))
        } else {
            Ok((used, None))
        }
    }

    fn end(&mut self) -> Result<(), Invalid> {
        if self.have == 0 {
            Ok(())
        } else {
            Err(Invalid("the input ended inside a fixed field"))
        }
    }
}

/// A piece of payload: the bytes of one input that belong to it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Piece {
    /// Where the bytes are in the input of the call that gave this piece.
    pub span: Span,
    /// Whether the payload ends with this piece.
    pub last: bool,
}

impl Found for Piece {
    fn last(&self) -> bool {
        self.last
    }
}

/// A payload of a known count of bytes. It gives one [`Piece`] for each
/// input the payload is in, and copies nothing. A payload of no bytes gives
/// one empty piece.
#[derive(Clone, Copy, Debug)]
pub struct Bytes {
    pub(crate) count: usize,
    pub(crate) left: usize,
}

impl Bytes {
    /// A parser at the start of `count` bytes.
    pub const fn new(count: usize) -> Self {
        Bytes { count, left: count }
    }
}

impl Parse for Bytes {
    type Out<'a> = Piece;

    #[inline]
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Option<Piece>), Invalid> {
        let take = self.left.min(input.len());
        if take == 0 && self.left != 0 {
            return Ok((0, None));
        }
        self.left = self.left.saturating_sub(take);
        let last = self.left == 0;
        if last {
            self.left = self.count;
        }
        let span = Span {
            start: 0,
            end: take,
        };
        Ok((take, Some(Piece { span, last })))
    }

    fn end(&mut self) -> Result<(), Invalid> {
        if self.left == self.count {
            Ok(())
        } else {
            Err(Invalid("the input ended inside a payload"))
        }
    }
}

/// The bytes before a delimiter. The first `held` bytes came in earlier
/// inputs and are in the parser, read with [`Until::held`]. The rest are
/// `here` in the input of the call that gave the line.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Line {
    /// How many of the line's bytes the parser holds.
    pub held: usize,
    /// The line's last bytes, in this input.
    pub here: Span,
}

impl Line {
    /// The count of bytes in the line, without its delimiter.
    pub const fn len(&self) -> usize {
        self.held.saturating_add(self.here.len())
    }

    /// Whether the line has no bytes.
    pub const fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

/// Bytes up to the delimiter `DELIM`, which is used and not given. A line
/// inside one input is not copied. A line cut across inputs has its earlier
/// bytes kept in a scratch of `CAP` bytes. A line longer than `CAP` is an
/// error wherever the input is cut.
#[derive(Clone, Copy, Debug)]
pub struct Until<const DELIM: u8, const CAP: usize> {
    pub(crate) scratch: [u8; CAP],
    pub(crate) len: usize,
    pub(crate) given: bool,
}

impl<const DELIM: u8, const CAP: usize> Until<DELIM, CAP> {
    /// A parser at the start of a line.
    pub const fn new() -> Self {
        Until {
            scratch: [0; CAP],
            len: 0,
            given: false,
        }
    }

    /// The bytes kept from earlier inputs. After a [`Line`] is given they
    /// stay until the next `feed`.
    pub fn held(&self) -> &[u8] {
        match self.scratch.get(..self.len) {
            Some(held) => held,
            None => &self.scratch,
        }
    }
}

impl<const DELIM: u8, const CAP: usize> Default for Until<DELIM, CAP> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const DELIM: u8, const CAP: usize> Parse for Until<DELIM, CAP> {
    type Out<'a> = Line;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Option<Line>), Invalid> {
        const LONG: Invalid = Invalid("a line is longer than its limit");
        if self.given {
            self.len = 0;
            self.given = false;
        }
        let held = self.len.min(CAP);
        let room = CAP.saturating_sub(held);
        match input.iter().position(|&byte| byte == DELIM) {
            Some(at) => {
                if at > room {
                    return Err(LONG);
                }
                self.len = held;
                self.given = true;
                let here = Span { start: 0, end: at };
                Ok((at.saturating_add(1), Some(Line { held, here })))
            }
            None => {
                let end = held.saturating_add(input.len());
                match self.scratch.get_mut(held..end) {
                    Some(to) if input.len() <= room => to.copy_from_slice(input),
                    _ => return Err(LONG),
                }
                self.len = end;
                Ok((input.len(), None))
            }
        }
    }

    fn end(&mut self) -> Result<(), Invalid> {
        if self.len == 0 || self.given {
            Ok(())
        } else {
            Err(Invalid("the input ended inside a line"))
        }
    }
}

/// What a [`Seq`] found: something from its first part or from its second.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Part<X, Y> {
    /// Found by the first part.
    First(X),
    /// Found by the second part.
    Second(Y),
}

impl<X, Y: Found> Found for Part<X, Y> {
    fn last(&self) -> bool {
        match self {
            Part::First(_) => false,
            Part::Second(found) => found.last(),
        }
    }
}

/// One part, then another. As a parser it reads a value of `A` and then a
/// value of `B`. As an emitter it writes `A` and then `B`.
#[derive(Clone, Copy, Debug)]
pub struct Seq<A, B> {
    pub(crate) first: A,
    pub(crate) second: B,
    pub(crate) on_second: bool,
}

impl<A, B> Seq<A, B> {
    /// The two parts in order, at the start of the first.
    pub const fn new(first: A, second: B) -> Self {
        Seq {
            first,
            second,
            on_second: false,
        }
    }

    /// The first part.
    pub const fn first(&self) -> &A {
        &self.first
    }

    /// The second part.
    pub const fn second(&self) -> &B {
        &self.second
    }
}

impl<A: Parse, B: Parse> Parse for Seq<A, B>
where
    for<'a> A::Out<'a>: Found,
    for<'a> B::Out<'a>: Found,
{
    type Out<'a> = Part<A::Out<'a>, B::Out<'a>>;

    #[inline]
    fn feed<'a>(&mut self, input: &'a [u8]) -> Result<(usize, Option<Self::Out<'a>>), Invalid> {
        if self.on_second {
            let (used, found) = self.second.feed(input)?;
            if found.as_ref().is_some_and(Found::last) {
                self.on_second = false;
            }
            Ok((used, found.map(Part::Second)))
        } else {
            let (used, found) = self.first.feed(input)?;
            if found.as_ref().is_some_and(Found::last) {
                self.on_second = true;
            }
            Ok((used, found.map(Part::First)))
        }
    }

    fn end(&mut self) -> Result<(), Invalid> {
        if self.on_second {
            Err(Invalid("the input ended between two parts"))
        } else {
            self.first.end()
        }
    }
}

/// Which of two choices.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    /// The first choice.
    A,
    /// The second choice.
    B,
}

/// One of two things: what an [`Alt`] found, or one of two emitters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arm<X, Y> {
    /// The first choice.
    A(X),
    /// The second choice.
    B(Y),
}

impl<X: Found, Y: Found> Found for Arm<X, Y> {
    fn last(&self) -> bool {
        match self {
            Arm::A(found) => found.last(),
            Arm::B(found) => found.last(),
        }
    }
}

/// One of two parsers, chosen by the first byte of the value. `pick` looks
/// at that byte and does not use it: the chosen parser reads it. A parser
/// cannot give bytes back, so the choice is made once and from one byte.
#[derive(Clone, Copy, Debug)]
pub struct Alt<A, B, F> {
    pub(crate) a: A,
    pub(crate) b: B,
    pub(crate) pick: F,
    pub(crate) side: Option<Side>,
}

impl<A, B, F: Fn(u8) -> Option<Side>> Alt<A, B, F> {
    /// The two choices and the function that picks one from a first byte.
    pub const fn new(a: A, b: B, pick: F) -> Self {
        Alt {
            a,
            b,
            pick,
            side: None,
        }
    }

    /// The first choice.
    pub const fn a(&self) -> &A {
        &self.a
    }

    /// The second choice.
    pub const fn b(&self) -> &B {
        &self.b
    }
}

impl<A: Parse, B: Parse, F: Fn(u8) -> Option<Side>> Parse for Alt<A, B, F>
where
    for<'a> A::Out<'a>: Found,
    for<'a> B::Out<'a>: Found,
{
    type Out<'a> = Arm<A::Out<'a>, B::Out<'a>>;

    #[inline]
    fn feed<'a>(&mut self, input: &'a [u8]) -> Result<(usize, Option<Self::Out<'a>>), Invalid> {
        let side = match self.side {
            Some(side) => side,
            None => {
                let Some(&byte) = input.first() else {
                    return Ok((0, None));
                };
                (self.pick)(byte).ok_or(Invalid("no choice starts with this byte"))?
            }
        };
        let (used, found) = match side {
            Side::A => {
                let (used, found) = self.a.feed(input)?;
                (used, found.map(Arm::A))
            }
            Side::B => {
                let (used, found) = self.b.feed(input)?;
                (used, found.map(Arm::B))
            }
        };
        self.side = if found.as_ref().is_some_and(Found::last) {
            None
        } else {
            Some(side)
        };
        Ok((used, found))
    }

    fn end(&mut self) -> Result<(), Invalid> {
        match self.side {
            None => Ok(()),
            Some(Side::A) => self.a.end(),
            Some(Side::B) => self.b.end(),
        }
    }
}

/// What a [`Repeat`] found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Item<X> {
    /// Something found in the value at this place in the list, counted
    /// from zero.
    Nth(usize, X),
    /// Every value has been read.
    End,
}

impl<X> Found for Item<X> {
    fn last(&self) -> bool {
        matches!(self, Item::End)
    }
}

/// A known count of values of one parser, then [`Item::End`]. The end
/// comes from a `feed` of its own, which uses no bytes, so a list of no
/// values still gives something.
#[derive(Clone, Copy, Debug)]
pub struct Repeat<P> {
    pub(crate) part: P,
    pub(crate) count: usize,
    pub(crate) done: usize,
}

impl<P> Repeat<P> {
    /// A parser at the start of `count` values of `part`.
    pub const fn new(part: P, count: usize) -> Self {
        Repeat {
            part,
            count,
            done: 0,
        }
    }

    /// The parser of each value.
    pub const fn part(&self) -> &P {
        &self.part
    }
}

impl<P: Parse> Parse for Repeat<P>
where
    for<'a> P::Out<'a>: Found,
{
    type Out<'a> = Item<P::Out<'a>>;

    #[inline]
    fn feed<'a>(&mut self, input: &'a [u8]) -> Result<(usize, Option<Self::Out<'a>>), Invalid> {
        if self.done >= self.count {
            self.done = 0;
            return Ok((0, Some(Item::End)));
        }
        let (used, found) = self.part.feed(input)?;
        let place = self.done;
        if found.as_ref().is_some_and(Found::last) {
            self.done = self.done.saturating_add(1);
        }
        Ok((used, found.map(|found| Item::Nth(place, found))))
    }

    fn end(&mut self) -> Result<(), Invalid> {
        if self.done == 0 {
            self.part.end()
        } else {
            Err(Invalid("the input ended inside a list"))
        }
    }
}
