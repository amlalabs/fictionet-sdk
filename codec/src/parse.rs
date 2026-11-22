//! Parsers pull bytes and retain only values and message positions.

use crate::error::Cut;
use crate::view::{Name, Place, Value, View};
use crate::{SM, Source};
use core::marker::PhantomData;
use fictionet_core::Time;

/// What a parser gives: part of a value, or the last part.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fed<T> {
    /// A part of the value; more parts follow.
    More(T),
    /// The last part of the value, or all of it.
    Last(T),
}

impl<T> Fed<T> {
    /// Applies `with` to the part, keeping whether it is the last.
    pub fn map<U>(self, with: impl FnOnce(T) -> U) -> Fed<U> {
        match self {
            Self::More(value) => Fed::More(with(value)),
            Self::Last(value) => Fed::Last(with(value)),
        }
    }
    /// Whether this is the last part.
    pub const fn is_last(&self) -> bool {
        matches!(self, Self::Last(_))
    }
    /// The part, whether it is the last or not.
    pub fn found(self) -> T {
        match self {
            Self::More(value) | Self::Last(value) => value,
        }
    }
}

/// A byte machine whose outputs hold values and positions, never input buffers.
pub trait Parse: SM<u8> + Source<Result<Fed<Self::Out>, Self::Error>> {
    /// What the parser gives for each part of a value.
    type Out;
    /// Each way the input can fail to be a value.
    type Error;
    /// Tells the parser the input has ended. Some parsers give their last
    /// output, or report a cut input, from `next` after this.
    ///
    /// # Errors
    ///
    /// Returns the parser's error when the input ended inside a value.
    /// Input that ends before the first byte of a value is not an error.
    fn end(&mut self) -> Result<(), Self::Error>;
    /// Puts the parser back at the start of a value, with the same
    /// settings.
    fn reset(&mut self);
    /// Shows a value using bytes supplied by their owner.
    fn show<V: View>(&self, found: &Self::Out, place: Place<'_>, output: &mut V);
}

/// A parser's byte meaning and its equivalent bulk transition.
pub trait Bytewise {
    /// Whether an output waits or the parser is finished.
    fn full(&self) -> bool;
    /// Takes one byte when the parser has room.
    fn byte(&mut self, byte: u8);
    /// Takes a prefix, leaving the state reached by taking each byte.
    fn run(&mut self, bytes: &[u8]) -> usize {
        let _ = bytes;
        0
    }
}

/// Takes visible runs and individual bytes until full or out of input.
#[inline]
pub fn pull<P: Bytewise, I: Source<u8>>(parser: &mut P, now: Time, inputs: &mut I) -> Option<Time> {
    let mut did = false;
    let mut going = !parser.full();
    while going {
        let ready = inputs.ready();
        if !ready.is_empty() {
            let taken = parser.run(ready);
            inputs.skip(taken);
            did = did || taken != 0;
        }
        if parser.full() {
            going = false;
        } else {
            match inputs.next() {
                Some(byte) => {
                    parser.byte(byte);
                    did = true;
                    going = !parser.full();
                }
                None => going = false,
            }
        }
    }
    if did { Some(now) } else { None }
}

/// Positions counted from the first byte of a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    /// The position of the first byte.
    pub start: usize,
    /// The position just after the last byte.
    pub end: usize,
}

impl Span {
    /// No bytes, at position zero.
    pub const EMPTY: Self = Self { start: 0, end: 0 };
    /// The count of bytes in the span, or zero if `end` is before `start`.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.end.saturating_sub(self.start)
    }
    /// Whether the span holds no bytes.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.end <= self.start
    }
    /// The bytes of `bytes` at this span, if the span is inside them.
    #[must_use]
    pub fn of<'a>(&self, bytes: &'a [u8]) -> Option<&'a [u8]> {
        bytes.get(self.start..self.end)
    }
    /// The span moved `by` bytes later, if both ends still fit a `usize`.
    #[must_use]
    pub const fn shifted(self, by: usize) -> Option<Self> {
        match (self.start.checked_add(by), self.end.checked_add(by)) {
            (Some(start), Some(end)) => Some(Self { start, end }),
            _ => None,
        }
    }
}

/// The bytes after the first `used`.
#[must_use]
pub fn rest(input: &[u8], used: usize) -> &[u8] {
    match input.get(used..) {
        Some(bytes) => bytes,
        None => &[],
    }
}

/// The byte at `at`, if there is one.
#[inline]
#[must_use]
pub fn byte_at(bytes: &[u8], at: usize) -> Option<u8> {
    match bytes.get(at) {
        Some(&byte) => Some(byte),
        None => None,
    }
}

/// The last byte, if there is one.
#[inline]
#[must_use]
pub fn last_byte(bytes: &[u8]) -> Option<u8> {
    match bytes.len().checked_sub(1) {
        Some(at) => byte_at(bytes, at),
        None => None,
    }
}

/// Borrowed bytes as the buffer of a [`Piece`](fictionet_core::Piece). `&[u8]` reaches
/// `AsRef<[u8]>` only through the standard library's blanket impls, which
/// the translation leaves as axioms; this impl is plain code.
#[derive(Clone, Copy, Debug)]
pub struct Borrowed<'a>(pub &'a [u8]);

impl AsRef<[u8]> for Borrowed<'_> {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        self.0
    }
}

/// A byte order for numbers on the wire.
pub trait Endian {
    /// Adds the next wire byte to a number that has `have` bytes so far.
    fn push(so_far: u64, have: u32, byte: u8) -> u64;

    /// Wire byte `index` of a number written in `width` bytes.
    fn byte(value: u64, index: u32, width: u32) -> u8;

    /// The number in `field`, at most eight bytes, read with one load.
    fn number(field: &[u8]) -> u64;
}

/// The bytes of `field`, at most eight, followed by zeros to make eight.
#[inline]
fn front_word(field: &[u8]) -> [u8; 8] {
    [
        byte_or_zero(field, 0),
        byte_or_zero(field, 1),
        byte_or_zero(field, 2),
        byte_or_zero(field, 3),
        byte_or_zero(field, 4),
        byte_or_zero(field, 5),
        byte_or_zero(field, 6),
        byte_or_zero(field, 7),
    ]
}

/// The byte at `at`, or zero past the end.
#[inline]
fn byte_or_zero(bytes: &[u8], at: usize) -> u8 {
    match bytes.get(at) {
        Some(&byte) => byte,
        None => 0,
    }
}

/// Big-endian: the most significant byte is first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Be;

/// Little-endian: the least significant byte is first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Le;

/// The byte of `value` that has `bytes` bytes below it.
const fn shifted_down(value: u64, bytes: u32) -> u8 {
    if bytes < 8 {
        (value >> (bytes * 8)) as u8
    } else {
        0
    }
}

impl Endian for Be {
    #[inline]
    fn push(so_far: u64, _: u32, byte: u8) -> u64 {
        so_far << 8 | u64::from(byte)
    }

    #[inline]
    fn byte(value: u64, index: u32, width: u32) -> u8 {
        shifted_down(value, width.saturating_sub(index.saturating_add(1)))
    }

    /// The eight bytes read big-endian, then the zeros after the field
    /// shifted out.
    #[inline]
    fn number(field: &[u8]) -> u64 {
        let value = u64::from_be_bytes(front_word(field));
        match 8usize.checked_sub(field.len()) {
            Some(zeros) if zeros < 8 => value >> (zeros * 8),
            _ => 0,
        }
    }
}

impl Endian for Le {
    #[inline]
    fn push(so_far: u64, have: u32, byte: u8) -> u64 {
        if have < 8 {
            so_far | u64::from(byte) << (have * 8)
        } else {
            so_far
        }
    }

    #[inline]
    fn byte(value: u64, index: u32, _: u32) -> u8 {
        shifted_down(value, index)
    }

    /// The eight bytes read little-endian: the zeros after the field add
    /// nothing.
    #[inline]
    fn number(field: &[u8]) -> u64 {
        u64::from_le_bytes(front_word(field))
    }
}

/// An unsigned number type a fixed-width field holds. The conversions are
/// casts guarded by `MAX`, which the proofs read directly.
pub trait Number: Copy {
    /// The largest value of the type.
    const MAX: u64;
    /// `value` as this type. Only called with `value <= MAX`.
    fn narrow(value: u64) -> Self;
    /// The value as a `u64`.
    fn wide(self) -> u64;
}

macro_rules! numbers {
    ($($ty:ty),*) => {$(
        impl Number for $ty {
            const MAX: u64 = <$ty>::MAX as u64;

            #[inline]
            fn narrow(value: u64) -> $ty {
                value as $ty
            }

            #[inline]
            fn wide(self) -> u64 {
                u64::from(self)
            }
        }
    )*};
}
numbers!(u8, u16, u32, u64);

/// `value` as a `T`, if a `T` holds it.
#[inline]
#[must_use]
pub fn narrow<T: Number>(value: u64) -> Option<T> {
    if value <= T::MAX {
        Some(T::narrow(value))
    } else {
        None
    }
}

/// `value` as a count, if a `usize` holds it.
#[inline]
#[must_use]
pub const fn count_of(value: u64) -> Option<usize> {
    if value <= usize::MAX as u64 {
        Some(value as usize)
    } else {
        None
    }
}

/// Why a fixed-width number cannot be read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UintError {
    /// The number does not fit the value type, or the width is not one to
    /// eight bytes.
    Large,
    /// The input ended inside the number.
    Cut,
}

/// A number of one to eight bytes in byte order `E`.
#[derive(Debug)]
pub struct Uint<const N: usize, E, T = u64> {
    so_far: u64,
    have: usize,
    given: bool,
    out: Option<Result<Fed<T>, UintError>>,
    kind: PhantomData<E>,
}

// Written out rather than derived: the derived `clone` clones each field,
// and the translation has no definition of `clone` for `Option`, `Result`
// or `PhantomData`.
impl<const N: usize, E, T: Copy> Clone for Uint<N, E, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<const N: usize, E, T: Copy> Copy for Uint<N, E, T> {}

impl<const N: usize, E, T> Uint<N, E, T> {
    /// A parser at the start of a number.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            so_far: 0,
            have: 0,
            given: false,
            out: None,
            kind: PhantomData,
        }
    }
}
impl<const N: usize, E: Endian, T: Number> Uint<N, E, T> {
    /// The number in the first `N` bytes of `bytes`, and `N`: what the
    /// parser gives from its start. `None` when `bytes` are fewer than `N`
    /// or the parser refuses the number.
    #[inline]
    #[must_use]
    pub fn read(bytes: &[u8]) -> Option<(T, usize)> {
        if N == 0 || N > 8 {
            return None;
        }
        let Some(field) = bytes.get(..N) else {
            return None;
        };
        let so_far = E::number(field);
        match narrow(so_far) {
            Some(value) => Some((value, N)),
            None => None,
        }
    }
}

impl<const N: usize, E, T> Default for Uint<N, E, T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize, E: Endian, T: Number> Bytewise for Uint<N, E, T> {
    fn full(&self) -> bool {
        self.given || N == 0 || N > 8
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        self.so_far = E::push(self.so_far, self.have as u32, byte);
        self.have = self.have.saturating_add(1);
        if self.have >= N {
            self.out = Some(match narrow(self.so_far) {
                Some(value) => Ok(Fed::Last(value)),
                None => Err(UintError::Large),
            });
            self.given = true;
        }
    }

    #[inline]
    fn run(&mut self, bytes: &[u8]) -> usize {
        let mut taken = 0usize;
        let mut going = !self.full();
        while going {
            match bytes.get(taken) {
                Some(&byte) => {
                    self.byte(byte);
                    taken += 1;
                    going = !self.full();
                }
                None => going = false,
            }
        }
        taken
    }
}
impl<const N: usize, E: Endian, T: Number> SM<u8> for Uint<N, E, T> {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        pull(self, now, inputs)
    }
}
impl<const N: usize, E, T> Source<Result<Fed<T>, UintError>> for Uint<N, E, T> {
    fn next(&mut self) -> Option<Result<Fed<T>, UintError>> {
        if !self.given && (N == 0 || N > 8) {
            self.given = true;
            return Some(Err(UintError::Large));
        }
        self.out.take()
    }
}
impl<const N: usize, E: Endian, T: Number> Parse for Uint<N, E, T> {
    type Out = T;
    type Error = UintError;
    fn end(&mut self) -> Result<(), UintError> {
        if self.given || self.have == 0 {
            Ok(())
        } else {
            Err(UintError::Cut)
        }
    }
    fn reset(&mut self) {
        *self = Self::new();
    }
    fn show<V: View>(&self, found: &T, place: Place<'_>, output: &mut V) {
        let value = Value::Number(u128::from(found.wide()));
        output.field(Name::Is("number"), place.at, value);
    }
}

/// A short fixed field represented by its numeric octets.
#[derive(Clone, Copy, Debug)]
pub struct ReadArray<const N: usize> {
    held: [u8; N],
    have: usize,
    given: bool,
    out: Option<Result<Fed<[u8; N]>, Cut>>,
}
impl<const N: usize> ReadArray<N> {
    /// A parser at the start of the field.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            held: [0; N],
            have: 0,
            given: false,
            out: None,
        }
    }
}
impl<const N: usize> ReadArray<N> {
    /// The first `N` bytes of `bytes`, and `N`: what the parser gives from
    /// its start. `None` when `bytes` are fewer than `N`.
    #[inline]
    #[must_use]
    pub fn read(bytes: &[u8]) -> Option<([u8; N], usize)> {
        let Some(field) = bytes.get(..N) else {
            return None;
        };
        match <[u8; N]>::try_from(field) {
            Ok(held) => Some((held, N)),
            Err(_) => None,
        }
    }
}

impl<const N: usize> Default for ReadArray<N> {
    fn default() -> Self {
        Self::new()
    }
}
impl<const N: usize> Bytewise for ReadArray<N> {
    fn full(&self) -> bool {
        self.given || self.have >= N
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        if let Some(slot) = self.held.get_mut(self.have) {
            *slot = byte;
            self.have = self.have.saturating_add(1);
            if self.have >= N {
                self.out = Some(Ok(Fed::Last(self.held)));
                self.given = true;
            }
        } else {
            self.out = Some(Err(Cut));
            self.given = true;
        }
    }

    #[inline]
    fn run(&mut self, bytes: &[u8]) -> usize {
        let mut taken = 0usize;
        let mut going = !self.full();
        while going {
            match bytes.get(taken) {
                Some(&byte) => {
                    self.byte(byte);
                    taken += 1;
                    going = !self.full();
                }
                None => going = false,
            }
        }
        taken
    }
}
impl<const N: usize> SM<u8> for ReadArray<N> {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        pull(self, now, inputs)
    }
}
impl<const N: usize> Source<Result<Fed<[u8; N]>, Cut>> for ReadArray<N> {
    fn next(&mut self) -> Option<Result<Fed<[u8; N]>, Cut>> {
        if !self.given && N == 0 {
            self.given = true;
            return Some(Ok(Fed::Last(self.held)));
        }
        self.out.take()
    }
}
impl<const N: usize> Parse for ReadArray<N> {
    type Out = [u8; N];
    type Error = Cut;
    fn end(&mut self) -> Result<(), Cut> {
        if self.given || self.have == 0 {
            Ok(())
        } else {
            Err(Cut)
        }
    }
    fn reset(&mut self) {
        *self = Self::new();
    }
    fn show<V: View>(&self, found: &[u8; N], place: Place<'_>, output: &mut V) {
        output.field(Name::Is("bytes"), place.at, Value::Bytes(found));
    }
}

/// Why a delimited line cannot be read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LineError {
    /// The line is too long for its length to fit a `usize`.
    Long,
    /// The input ended before the delimiter.
    Cut,
}

/// Positions of the bytes before `DELIM`. The delimiter is consumed.
#[derive(Clone, Copy, Debug)]
pub struct Until<const DELIM: u8> {
    len: usize,
    given: bool,
    out: Option<Result<Fed<Span>, LineError>>,
}
impl<const DELIM: u8> Until<DELIM> {
    /// A parser at the start of a line.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            len: 0,
            given: false,
            out: None,
        }
    }
}
impl<const DELIM: u8> Default for Until<DELIM> {
    fn default() -> Self {
        Self::new()
    }
}
struct Before<const DELIM: u8>;

impl<const DELIM: u8> crate::ascii::Class for Before<DELIM> {
    fn has(byte: u8) -> bool {
        byte != DELIM
    }
}

impl<const DELIM: u8> Bytewise for Until<DELIM> {
    fn full(&self) -> bool {
        self.given
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        if byte == DELIM {
            self.out = Some(Ok(Fed::Last(Span {
                start: 0,
                end: self.len,
            })));
            self.given = true;
        } else if let Some(len) = self.len.checked_add(1) {
            self.len = len;
        } else {
            self.out = Some(Err(LineError::Long));
            self.given = true;
        }
    }

    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full() {
            return 0;
        }
        let count =
            crate::ascii::leading::<Before<DELIM>>(bytes).min(usize::MAX.saturating_sub(self.len));
        self.len = self.len.saturating_add(count);
        count
    }
}
impl<const DELIM: u8> SM<u8> for Until<DELIM> {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        pull(self, now, inputs)
    }
}
impl<const DELIM: u8> Source<Result<Fed<Span>, LineError>> for Until<DELIM> {
    fn next(&mut self) -> Option<Result<Fed<Span>, LineError>> {
        self.out.take()
    }
}
impl<const DELIM: u8> Parse for Until<DELIM> {
    type Out = Span;
    type Error = LineError;
    fn end(&mut self) -> Result<(), LineError> {
        if self.given || self.len == 0 {
            Ok(())
        } else {
            Err(LineError::Cut)
        }
    }
    fn reset(&mut self) {
        *self = Self::new();
    }
    fn show<V: View>(&self, found: &Span, place: Place<'_>, output: &mut V) {
        let span = place.span(*found);
        match span.of(place.input) {
            Some(bytes) => output.field(Name::Is("line"), span, Value::Text(bytes)),
            None => output.field(Name::Is("line"), span, Value::Missing),
        }
    }
}

/// What a [`Seq`] found: a part from its first parser or from its second.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Part<X, Y> {
    /// A part of the first value.
    First(X),
    /// A part of the second value.
    Second(Y),
}
/// Why a [`Seq`] cannot read its input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SeqError<A, B> {
    /// The first parser failed.
    First(A),
    /// The second parser failed.
    Second(B),
    /// The input ended before the second parser gave its last part.
    Cut,
}

/// One parser or emitter followed by another.
#[derive(Clone, Copy, Debug)]
pub struct Seq<A, B> {
    pub(crate) first: A,
    pub(crate) second: B,
    pub(crate) on_second: bool,
    pub(crate) given: bool,
    ended: bool,
}
impl<A, B> Seq<A, B> {
    /// `first`, and then `second` once `first` is done.
    pub const fn new(first: A, second: B) -> Self {
        Self {
            first,
            second,
            on_second: false,
            given: false,
            ended: false,
        }
    }
    /// The first parser or emitter.
    pub const fn first(&self) -> &A {
        &self.first
    }
    /// The second parser or emitter.
    pub const fn second(&self) -> &B {
        &self.second
    }
}
impl<A: Parse + Bytewise, B: Parse + Bytewise> Bytewise for Seq<A, B> {
    fn full(&self) -> bool {
        self.given
            || self.ended
            || if self.on_second {
                self.second.full()
            } else {
                self.first.full()
            }
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        if self.on_second {
            self.second.byte(byte);
        } else {
            self.first.byte(byte);
        }
    }
}
impl<A: Parse + Bytewise, B: Parse + Bytewise> SM<u8> for Seq<A, B> {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        pull(self, now, inputs)
    }
}
impl<A: Parse, B: Parse> Source<Result<Fed<Part<A::Out, B::Out>>, SeqError<A::Error, B::Error>>>
    for Seq<A, B>
{
    fn next(&mut self) -> Option<Result<Fed<Part<A::Out, B::Out>>, SeqError<A::Error, B::Error>>> {
        if self.given {
            return None;
        }
        if self.on_second {
            if self.ended
                && let Err(error) = self.second.end()
            {
                self.given = true;
                return Some(Err(SeqError::Second(error)));
            }
            let out = match self.second.next() {
                Some(out) => out,
                None if self.ended => {
                    self.given = true;
                    return Some(Err(SeqError::Cut));
                }
                None => return None,
            };
            match out {
                Ok(fed) => {
                    self.given = fed.is_last();
                    Some(Ok(fed.map(Part::Second)))
                }
                Err(error) => {
                    self.given = true;
                    Some(Err(SeqError::Second(error)))
                }
            }
        } else {
            match self.first.next() {
                Some(Ok(fed)) => {
                    self.on_second = fed.is_last();
                    Some(Ok(Fed::More(Part::First(fed.found()))))
                }
                Some(Err(error)) => {
                    self.given = true;
                    Some(Err(SeqError::First(error)))
                }
                None => None,
            }
        }
    }
}
impl<A: Parse + Bytewise, B: Parse + Bytewise> Parse for Seq<A, B> {
    type Out = Part<A::Out, B::Out>;
    type Error = SeqError<A::Error, B::Error>;
    fn end(&mut self) -> Result<(), Self::Error> {
        if self.given {
            return Ok(());
        }
        self.ended = true;
        if self.on_second {
            self.second.end().map_err(SeqError::Second)
        } else {
            self.first.end().map_err(SeqError::First)
        }
    }
    fn reset(&mut self) {
        self.first.reset();
        self.second.reset();
        self.on_second = false;
        self.given = false;
        self.ended = false;
    }
    fn show<V: View>(&self, found: &Self::Out, mut place: Place<'_>, output: &mut V) {
        place.fed = place.at.start;
        match found {
            Part::First(found) => self.first.show(found, place, output),
            Part::Second(found) => self.second.show(found, place, output),
        }
    }
}

/// What a [`Repeat`] found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Item<X> {
    /// A part of the value at this place, counted from zero.
    Nth(usize, X),
    /// All the values have been read.
    End,
}
/// Why a [`Repeat`] cannot read its input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RepeatError<E> {
    /// The parser of a value failed.
    Item(E),
    /// The input ended after some of the values but before all of them.
    Cut,
}

/// A fixed number of values, followed by an end marker.
#[derive(Clone, Copy, Debug)]
pub struct Repeat<P> {
    part: P,
    count: usize,
    done: usize,
    given: bool,
}
impl<P> Repeat<P> {
    /// `count` values, each read by `part`.
    pub const fn new(part: P, count: usize) -> Self {
        Self {
            part,
            count,
            done: 0,
            given: false,
        }
    }
    /// The parser each value is read by.
    pub const fn part(&self) -> &P {
        &self.part
    }
}
impl<P: Parse + Bytewise> Bytewise for Repeat<P> {
    fn full(&self) -> bool {
        self.given || self.done >= self.count || self.part.full()
    }

    fn byte(&mut self, byte: u8) {
        if !self.full() {
            self.part.byte(byte);
        }
    }
}
impl<P: Parse + Bytewise> SM<u8> for Repeat<P> {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        pull(self, now, inputs)
    }
}
impl<P: Parse> Source<Result<Fed<Item<P::Out>>, RepeatError<P::Error>>> for Repeat<P> {
    fn next(&mut self) -> Option<Result<Fed<Item<P::Out>>, RepeatError<P::Error>>> {
        if self.given {
            return None;
        }
        if self.done >= self.count {
            self.given = true;
            return Some(Ok(Fed::Last(Item::End)));
        }
        match self.part.next() {
            Some(Ok(fed)) => {
                let nth = self.done;
                if fed.is_last() {
                    self.done = self.done.saturating_add(1);
                    self.part.reset();
                }
                Some(Ok(Fed::More(Item::Nth(nth, fed.found()))))
            }
            Some(Err(error)) => {
                self.given = true;
                Some(Err(RepeatError::Item(error)))
            }
            None => None,
        }
    }
}
impl<P: Parse + Bytewise> Parse for Repeat<P> {
    type Out = Item<P::Out>;
    type Error = RepeatError<P::Error>;
    fn end(&mut self) -> Result<(), Self::Error> {
        if self.given {
            return Ok(());
        }
        if self.done >= self.count {
            return Ok(());
        }
        self.part.end().map_err(|error| RepeatError::Item(error))?;
        if self.done == 0 {
            Ok(())
        } else {
            Err(RepeatError::Cut)
        }
    }
    fn reset(&mut self) {
        self.part.reset();
        self.done = 0;
        self.given = false;
    }
    fn show<V: View>(&self, found: &Self::Out, mut place: Place<'_>, output: &mut V) {
        if let Item::Nth(nth, found) = found {
            output.open(Name::Nth(*nth), place.at);
            place.fed = place.at.start;
            self.part.show(found, place, output);
            output.close();
        }
    }
}
