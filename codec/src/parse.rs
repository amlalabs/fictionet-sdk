//! Parsers: state machines that are fed bytes.
//!
//! A parser is a struct. [`Parse::feed`] gives it the bytes there are. It
//! says how many it used and what it found. The input may be cut at any
//! byte: a number that spans two inputs is assembled in the parser's fields,
//! and payload that spans two inputs comes out once per input, as a
//! [`Span`] of that input. So a parser copies no payload and holds no input.
//!
//! Four rules hold for every parser here:
//!
//! - A `feed` with input uses at least one byte or finds something, until
//!   the parser has given the last output of its value.
//! - However the input is cut, the same things come out, with payload
//!   spans cut where the input was.
//! - After [`Fed::Last`], or a last output from [`Parse::end`], the parser
//!   uses nothing and gives nothing until [`Parse::reset`]. A value of no
//!   bytes (an empty list, a payload of zero bytes) is given once.
//! - After an error the parser is reset before it is fed again.
//!
//! To read one value, call `feed` with the unused bytes until it gives
//! [`Fed::Last`]. When the input is over, call `end`: a value that runs to
//! the end of its input gives its last output there. To read the next
//! value, `reset` the parser.

use crate::view::{Name, Place, Value, View};

use core::convert::Infallible;
use core::marker::PhantomData;

use crate::error::Cut;
use crate::held::{Scratch, Text};

/// What one `feed` found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Fed<T> {
    /// Nothing yet: the parser needs more input.
    Nothing,
    /// Something, and the value goes on.
    More(T),
    /// The last output of the value.
    Last(T),
}

impl<T> Fed<T> {
    /// What was found, changed by `with`.
    #[inline]
    pub fn map<U>(self, with: impl FnOnce(T) -> U) -> Fed<U> {
        match self {
            Fed::Nothing => Fed::Nothing,
            Fed::More(found) => Fed::More(with(found)),
            Fed::Last(found) => Fed::Last(with(found)),
        }
    }

    /// Whether this is the last output of the value.
    pub const fn is_last(&self) -> bool {
        matches!(self, Fed::Last(_))
    }

    /// What was found, if anything was.
    pub fn found(self) -> Option<T> {
        match self {
            Fed::Nothing => None,
            Fed::More(found) | Fed::Last(found) => Some(found),
        }
    }
}

/// A parser. Feed it the bytes there are. It says how many it used and what
/// it found.
pub trait Parse {
    /// What the parser finds. It borrows only the input of the call that
    /// gave it.
    type Out<'a>;

    /// Each way the input can be wrong.
    type Error;

    /// Reads from the start of `input`. Gives the count of bytes used, and
    /// what those bytes completed, if anything.
    fn feed<'a>(&mut self, input: &'a [u8]) -> Result<(usize, Fed<Self::Out<'a>>), Self::Error>;

    /// Says the input is over. A value that runs to the end of its input
    /// gives its last output here. Between values this gives nothing.
    /// Inside any other value it is an error.
    fn end(&mut self) -> Result<Option<Self::Out<'static>>, Self::Error>;

    /// Puts the parser at the start of a value.
    fn reset(&mut self);

    /// Shows what this parser found. Call before feeding the parser again,
    /// while any text retained in its scratch still belongs to this value.
    fn show<V: crate::view::View>(
        &self,
        found: &Self::Out<'_>,
        place: crate::view::Place<'_>,
        view: &mut V,
    );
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

    /// The same span counted from a point `by` bytes earlier, if its
    /// positions can still be counted.
    pub fn shifted(self, by: usize) -> Option<Span> {
        Some(Span {
            start: self.start.checked_add(by)?,
            end: self.end.checked_add(by)?,
        })
    }
}

/// The bytes of `input` after its first `used`.
#[inline]
pub fn rest(input: &[u8], used: usize) -> &[u8] {
    match input.get(used..) {
        Some(rest) => rest,
        None => &[],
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

/// Why bytes are not a [`Uint`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UintError {
    /// The number is too large for the type it is given out as.
    Large,
    /// The input ended inside the number.
    Cut,
}

/// A number of `N` bytes, from 1 to 8, in byte order `E`, given out as a
/// `T`. A number cut across inputs is assembled here.
#[derive(Clone, Copy, Debug)]
pub struct Uint<const N: usize, E, T = u64> {
    pub(crate) so_far: u64,
    pub(crate) have: u8,
    pub(crate) given: bool,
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
            given: false,
            kind: PhantomData,
        }
    }
}

impl<const N: usize, E, T> Default for Uint<N, E, T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize, E: Endian, T> Parse for Uint<N, E, T>
where
    T: TryFrom<u64> + Copy,
    u128: TryFrom<T>,
{
    type Out<'a> = T;
    type Error = UintError;

    #[inline]
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<T>), UintError> {
        if self.given {
            return Ok((0, Fed::Nothing));
        }
        let (used, value) = if self.have == 0
            && let Some(whole) = input.first_chunk::<N>()
        {
            (N, E::whole(whole))
        } else {
            let mut used = 0usize;
            for &byte in input {
                if usize::from(self.have) >= N {
                    break;
                }
                self.so_far = E::push(self.so_far, u32::from(self.have), byte);
                self.have = self.have.saturating_add(1);
                used = used.saturating_add(1);
            }
            if usize::from(self.have) < N {
                return Ok((used, Fed::Nothing));
            }
            (used, self.so_far)
        };
        self.so_far = 0;
        self.have = 0;
        self.given = true;
        match T::try_from(value) {
            Ok(value) => Ok((used, Fed::Last(value))),
            Err(_) => Err(UintError::Large),
        }
    }

    fn end(&mut self) -> Result<Option<T>, UintError> {
        if self.have == 0 {
            Ok(None)
        } else {
            Err(UintError::Cut)
        }
    }

    fn reset(&mut self) {
        *self = Self::new();
    }

    fn show<V: View>(&self, found: &T, place: Place<'_>, view: &mut V) {
        let value = match u128::try_from(*found) {
            Ok(number) => Value::Number(number),
            Err(_) => Value::Missing,
        };
        view.field(Name::Is("number"), place.at, value);
    }
}

/// `N` bytes copied into an array, for short fixed fields such as an
/// address. Payload is read with [`Bytes`], which copies nothing.
#[derive(Clone, Copy, Debug)]
pub struct Array<const N: usize> {
    pub(crate) held: [u8; N],
    pub(crate) have: usize,
    pub(crate) given: bool,
}

impl<const N: usize> Array<N> {
    /// A parser at the start of the bytes.
    pub const fn new() -> Self {
        Array {
            held: [0; N],
            have: 0,
            given: false,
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
    type Error = Cut;

    #[inline]
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<[u8; N]>), Cut> {
        if self.given {
            return Ok((0, Fed::Nothing));
        }
        if self.have == 0
            && let Some(whole) = input.first_chunk::<N>()
        {
            self.given = true;
            return Ok((N, Fed::Last(*whole)));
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
            self.given = true;
            Ok((used, Fed::Last(self.held)))
        } else {
            Ok((used, Fed::Nothing))
        }
    }

    fn end(&mut self) -> Result<Option<[u8; N]>, Cut> {
        if self.have == 0 { Ok(None) } else { Err(Cut) }
    }

    fn reset(&mut self) {
        self.have = 0;
        self.given = false;
    }

    fn show<V: View>(&self, found: &[u8; N], place: Place<'_>, view: &mut V) {
        view.field(Name::Is("bytes"), place.at, Value::Bytes(found));
    }
}

/// A payload of a known count of bytes. It gives one [`Span`] for each
/// input the payload is in, the last as [`Fed::Last`], and copies nothing.
/// A payload of no bytes gives one empty span.
#[derive(Clone, Copy, Debug)]
pub struct Bytes {
    pub(crate) count: usize,
    pub(crate) left: usize,
    pub(crate) given: bool,
}

impl Bytes {
    /// A parser at the start of `count` bytes.
    pub const fn new(count: usize) -> Self {
        Bytes {
            count,
            left: count,
            given: false,
        }
    }

    /// The count of bytes still to come.
    pub const fn left(&self) -> usize {
        self.left
    }
}

impl Parse for Bytes {
    type Out<'a> = Span;
    type Error = Cut;

    #[inline]
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Span>), Cut> {
        let take = self.left.min(input.len());
        if self.given || (take == 0 && self.left != 0) {
            return Ok((0, Fed::Nothing));
        }
        self.left = self.left.saturating_sub(take);
        let span = Span {
            start: 0,
            end: take,
        };
        if self.left == 0 {
            self.given = true;
            Ok((take, Fed::Last(span)))
        } else {
            Ok((take, Fed::More(span)))
        }
    }

    fn end(&mut self) -> Result<Option<Span>, Cut> {
        if self.given || self.left == self.count {
            Ok(None)
        } else {
            Err(Cut)
        }
    }

    fn reset(&mut self) {
        self.left = self.count;
        self.given = false;
    }

    fn show<V: View>(&self, found: &Span, place: Place<'_>, view: &mut V) {
        let span = place.span(*found);
        view.field(Name::Is("bytes"), span, place.bytes(span));
    }
}

/// A payload that runs to the end of its input. It gives one [`Span`] for
/// each input, and [`Parse::end`] gives the last one, which is empty.
#[derive(Clone, Copy, Debug, Default)]
pub struct Rest {
    pub(crate) given: bool,
}

impl Rest {
    /// A parser at the start of the payload.
    pub const fn new() -> Self {
        Rest { given: false }
    }
}

impl Parse for Rest {
    type Out<'a> = Span;
    type Error = Infallible;

    #[inline]
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Span>), Infallible> {
        if self.given || input.is_empty() {
            return Ok((0, Fed::Nothing));
        }
        let span = Span {
            start: 0,
            end: input.len(),
        };
        Ok((input.len(), Fed::More(span)))
    }

    fn end(&mut self) -> Result<Option<Span>, Infallible> {
        if self.given {
            return Ok(None);
        }
        self.given = true;
        Ok(Some(Span::EMPTY))
    }

    fn reset(&mut self) {
        self.given = false;
    }

    fn show<V: View>(&self, found: &Span, place: Place<'_>, view: &mut V) {
        let span = place.span(*found);
        view.field(Name::Is("bytes"), span, place.bytes(span));
    }
}

/// Why bytes are not a line an [`Until`] reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LineError {
    /// The line is longer than the parser's scratch.
    Long,
    /// The input ended inside the line.
    Cut,
}

/// Bytes up to the delimiter `DELIM`, which is used and not given. The
/// line comes out as a [`Text`], read with [`Until::held`] and the input
/// of the call that gave it. A line inside one input is not copied. A line
/// cut across inputs is kept in a scratch of `CAP` bytes. A line longer
/// than `CAP` is an error wherever the input is cut.
#[derive(Clone, Copy, Debug)]
pub struct Until<const DELIM: u8, const CAP: usize> {
    pub(crate) scratch: Scratch<CAP>,
    pub(crate) given: bool,
}

impl<const DELIM: u8, const CAP: usize> Until<DELIM, CAP> {
    /// A parser at the start of a line.
    pub const fn new() -> Self {
        Until {
            scratch: Scratch::new(),
            given: false,
        }
    }

    /// The bytes kept from earlier inputs. After a line is given they stay
    /// until the parser is reset.
    pub fn held(&self) -> &[u8] {
        self.scratch.bytes()
    }
}

impl<const DELIM: u8, const CAP: usize> Default for Until<DELIM, CAP> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const DELIM: u8, const CAP: usize> Parse for Until<DELIM, CAP> {
    type Out<'a> = Text;
    type Error = LineError;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Text>), LineError> {
        if self.given {
            return Ok((0, Fed::Nothing));
        }
        let Some(at) = input.iter().position(|&byte| byte == DELIM) else {
            self.scratch.extend(input).map_err(|_| LineError::Long)?;
            return Ok((input.len(), Fed::Nothing));
        };
        let used = at.saturating_add(1);
        let line = match input.get(..at) {
            Some(line) => line,
            None => input,
        };
        let text = if self.scratch.is_empty() {
            if at > CAP {
                return Err(LineError::Long);
            }
            Text::input(Span { start: 0, end: at })
        } else {
            self.scratch.extend(line).map_err(|_| LineError::Long)?;
            self.scratch.since(0)
        };
        self.given = true;
        Ok((used, Fed::Last(text)))
    }

    fn end(&mut self) -> Result<Option<Text>, LineError> {
        if self.given || self.scratch.is_empty() {
            Ok(None)
        } else {
            Err(LineError::Cut)
        }
    }

    fn reset(&mut self) {
        self.scratch.clear();
        self.given = false;
    }

    fn show<V: View>(&self, found: &Text, place: Place<'_>, view: &mut V) {
        let (span, value) = place.text(*found, self.held());
        view.field(Name::Is("line"), span, value);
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

/// Why bytes are not what a [`Seq`] reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SeqError<A, B> {
    /// The first part refused its bytes.
    First(A),
    /// The second part refused its bytes.
    Second(B),
    /// The input ended after the first part and before the second ended.
    Cut,
}

/// One part, then another. As a parser it reads a value of `A` and then a
/// value of `B`, and the last output of `B` is its own last. As an emitter
/// it writes `A` and then `B`.
#[derive(Clone, Copy, Debug)]
pub struct Seq<A, B> {
    pub(crate) first: A,
    pub(crate) second: B,
    pub(crate) on_second: bool,
    pub(crate) given: bool,
}

impl<A, B> Seq<A, B> {
    /// The two parts in order, at the start of the first.
    pub const fn new(first: A, second: B) -> Self {
        Seq {
            first,
            second,
            on_second: false,
            given: false,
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

impl<A: Parse, B: Parse> Parse for Seq<A, B> {
    type Out<'a> = Part<A::Out<'a>, B::Out<'a>>;
    type Error = SeqError<A::Error, B::Error>;

    #[inline]
    fn feed<'a>(&mut self, input: &'a [u8]) -> Result<(usize, Fed<Self::Out<'a>>), Self::Error> {
        if self.on_second {
            let (used, fed) = self.second.feed(input).map_err(SeqError::Second)?;
            self.given |= fed.is_last();
            return Ok((used, fed.map(Part::Second)));
        }
        let (used, fed) = self.first.feed(input).map_err(SeqError::First)?;
        Ok(match fed {
            Fed::Nothing => (used, Fed::Nothing),
            Fed::More(found) => (used, Fed::More(Part::First(found))),
            Fed::Last(found) => {
                self.on_second = true;
                (used, Fed::More(Part::First(found)))
            }
        })
    }

    fn end(&mut self) -> Result<Option<Self::Out<'static>>, Self::Error> {
        if self.given {
            return Ok(None);
        }
        if self.on_second {
            return match self.second.end().map_err(SeqError::Second)? {
                Some(found) => {
                    self.given = true;
                    Ok(Some(Part::Second(found)))
                }
                None => Err(SeqError::Cut),
            };
        }
        match self.first.end().map_err(SeqError::First)? {
            Some(_) => Err(SeqError::Cut),
            None => Ok(None),
        }
    }

    fn reset(&mut self) {
        self.first.reset();
        self.second.reset();
        self.on_second = false;
        self.given = false;
    }

    fn show<V: View>(&self, found: &Self::Out<'_>, place: Place<'_>, view: &mut V) {
        match found {
            Part::First(found) => self.first.show(found, place, view),
            Part::Second(found) => self.second.show(found, place, view),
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

/// Why bytes are not what an [`Alt`] reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AltError<A, B> {
    /// No choice starts with this byte.
    Unknown(u8),
    /// The first choice refused its bytes.
    A(A),
    /// The second choice refused its bytes.
    B(B),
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

impl<A: Parse, B: Parse, F: Fn(u8) -> Option<Side>> Parse for Alt<A, B, F> {
    type Out<'a> = Arm<A::Out<'a>, B::Out<'a>>;
    type Error = AltError<A::Error, B::Error>;

    #[inline]
    fn feed<'a>(&mut self, input: &'a [u8]) -> Result<(usize, Fed<Self::Out<'a>>), Self::Error> {
        let side = match self.side {
            Some(side) => side,
            None => {
                let Some(&byte) = input.first() else {
                    return Ok((0, Fed::Nothing));
                };
                let side = (self.pick)(byte).ok_or(AltError::Unknown(byte))?;
                self.side = Some(side);
                side
            }
        };
        Ok(match side {
            Side::A => {
                let (used, fed) = self.a.feed(input).map_err(AltError::A)?;
                (used, fed.map(Arm::A))
            }
            Side::B => {
                let (used, fed) = self.b.feed(input).map_err(AltError::B)?;
                (used, fed.map(Arm::B))
            }
        })
    }

    fn end(&mut self) -> Result<Option<Self::Out<'static>>, Self::Error> {
        Ok(match self.side {
            None => None,
            Some(Side::A) => self.a.end().map_err(AltError::A)?.map(Arm::A),
            Some(Side::B) => self.b.end().map_err(AltError::B)?.map(Arm::B),
        })
    }

    fn reset(&mut self) {
        self.a.reset();
        self.b.reset();
        self.side = None;
    }

    fn show<V: View>(&self, found: &Self::Out<'_>, place: Place<'_>, view: &mut V) {
        match found {
            Arm::A(found) => self.a.show(found, place, view),
            Arm::B(found) => self.b.show(found, place, view),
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

/// Why bytes are not what a [`Repeat`] reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RepeatError<E> {
    /// A value of the list refused its bytes.
    Item(E),
    /// The input ended inside the list.
    Cut,
}

/// A known count of values of one parser, then [`Item::End`] as the last
/// output. The end comes from a `feed` of its own, which uses no bytes, so
/// a list of no values still gives something, once.
#[derive(Clone, Copy, Debug)]
pub struct Repeat<P> {
    pub(crate) part: P,
    pub(crate) count: usize,
    pub(crate) done: usize,
    pub(crate) given: bool,
}

impl<P> Repeat<P> {
    /// A parser at the start of `count` values of `part`.
    pub const fn new(part: P, count: usize) -> Self {
        Repeat {
            part,
            count,
            done: 0,
            given: false,
        }
    }

    /// The parser of each value.
    pub const fn part(&self) -> &P {
        &self.part
    }
}

impl<P: Parse> Parse for Repeat<P> {
    type Out<'a> = Item<P::Out<'a>>;
    type Error = RepeatError<P::Error>;

    #[inline]
    fn feed<'a>(&mut self, input: &'a [u8]) -> Result<(usize, Fed<Self::Out<'a>>), Self::Error> {
        if self.given {
            return Ok((0, Fed::Nothing));
        }
        if self.done >= self.count {
            self.given = true;
            return Ok((0, Fed::Last(Item::End)));
        }
        let (used, fed) = self.part.feed(input).map_err(RepeatError::Item)?;
        let place = self.done;
        if fed.is_last() {
            self.done = self.done.saturating_add(1);
            self.part.reset();
        }
        Ok((
            used,
            match fed.found() {
                Some(found) => Fed::More(Item::Nth(place, found)),
                None => Fed::Nothing,
            },
        ))
    }

    fn end(&mut self) -> Result<Option<Self::Out<'static>>, Self::Error> {
        if self.given {
            return Ok(None);
        }
        if self.done >= self.count {
            self.given = true;
            return Ok(Some(Item::End));
        }
        match self.part.end().map_err(RepeatError::Item)? {
            None if self.done == 0 => Ok(None),
            _ => Err(RepeatError::Cut),
        }
    }

    fn reset(&mut self) {
        self.part.reset();
        self.done = 0;
        self.given = false;
    }

    fn show<V: View>(&self, found: &Self::Out<'_>, place: Place<'_>, view: &mut V) {
        if let Item::Nth(nth, found) = found {
            view.open(Name::Nth(*nth), place.at);
            self.part.show(found, place, view);
            view.close();
        }
    }
}
