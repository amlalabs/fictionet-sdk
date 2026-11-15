//! Parsers pull bytes and retain only values and message positions.

use crate::error::Cut;
use crate::view::{Name, Place, Value, View};
use core::marker::PhantomData;
use fictionet_core::{SM, Source, Time};

/// What a parser gives: part of a value, or the last part.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fed<T> {
    More(T),
    Last(T),
}

impl<T> Fed<T> {
    pub fn map<U>(self, with: impl FnOnce(T) -> U) -> Fed<U> {
        match self {
            Self::More(value) => Fed::More(with(value)),
            Self::Last(value) => Fed::Last(with(value)),
        }
    }
    pub const fn is_last(&self) -> bool {
        matches!(self, Self::Last(_))
    }
    pub fn found(self) -> T {
        match self {
            Self::More(value) | Self::Last(value) => value,
        }
    }
}

/// A byte machine whose outputs hold values and positions, never input buffers.
pub trait Parse: SM<u8> + Source<Result<Fed<Self::Out>, Self::Error>> {
    type Out;
    type Error;
    fn end(&mut self) -> Result<(), Self::Error>;
    fn reset(&mut self);
    /// Shows a value using bytes supplied by their owner.
    fn show<V: View>(&self, found: &Self::Out, place: Place<'_>, output: &mut V);
}

/// Positions counted from the first byte of a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub const EMPTY: Self = Self { start: 0, end: 0 };
    pub const fn len(&self) -> usize {
        self.end.saturating_sub(self.start)
    }
    pub const fn is_empty(&self) -> bool {
        self.end <= self.start
    }
    pub fn of<'a>(&self, bytes: &'a [u8]) -> Option<&'a [u8]> {
        bytes.get(self.start..self.end)
    }
    pub fn shifted(self, by: usize) -> Option<Self> {
        Some(Self {
            start: self.start.checked_add(by)?,
            end: self.end.checked_add(by)?,
        })
    }
}

/// The bytes after the first `used`.
pub fn rest(input: &[u8], used: usize) -> &[u8] {
    match input.get(used..) {
        Some(bytes) => bytes,
        None => &[],
    }
}

/// A byte order for numbers on the wire.
pub trait Endian {
    /// Adds the next wire byte to a number that has `have` bytes so far.
    fn push(so_far: u64, have: u32, byte: u8) -> u64;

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
    fn byte(value: u64, index: u32, _: u32) -> u8 {
        shifted_down(value, index)
    }
}

/// Why a fixed-width number cannot be read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UintError {
    Large,
    Cut,
}

/// A number of one to eight bytes in byte order `E`.
#[derive(Clone, Copy, Debug)]
pub struct Uint<const N: usize, E, T = u64> {
    so_far: u64,
    have: usize,
    given: bool,
    out: Option<Result<Fed<T>, UintError>>,
    kind: PhantomData<E>,
}

impl<const N: usize, E, T> Uint<N, E, T> {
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
impl<const N: usize, E, T> Default for Uint<N, E, T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize, E: Endian, T: TryFrom<u64>> SM<u8> for Uint<N, E, T> {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.given {
            return None;
        }
        if N == 0 || N > 8 {
            self.out = Some(Err(UintError::Large));
            self.given = true;
            return Some(now);
        }
        let mut did = false;
        let mut exhausted = false;
        while self.have < N && !exhausted {
            match inputs.next() {
                Some(byte) => {
                    self.so_far = E::push(self.so_far, self.have as u32, byte);
                    self.have = self.have.saturating_add(1);
                    did = true;
                }
                None => exhausted = true,
            }
        }
        if self.have >= N {
            self.out = Some(
                T::try_from(self.so_far)
                    .map(Fed::Last)
                    .map_err(|_| UintError::Large),
            );
            self.given = true;
            did = true;
        }
        if did { Some(now) } else { None }
    }
}
impl<const N: usize, E, T> Source<Result<Fed<T>, UintError>> for Uint<N, E, T> {
    fn next(&mut self) -> Option<Result<Fed<T>, UintError>> {
        self.out.take()
    }
}
impl<const N: usize, E: Endian, T> Parse for Uint<N, E, T>
where
    T: TryFrom<u64> + Copy,
    u128: TryFrom<T>,
{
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
        let value = match u128::try_from(*found) {
            Ok(number) => Value::Number(number),
            Err(_) => Value::Missing,
        };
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
    pub const fn new() -> Self {
        Self {
            held: [0; N],
            have: 0,
            given: false,
            out: None,
        }
    }
}
impl<const N: usize> Default for ReadArray<N> {
    fn default() -> Self {
        Self::new()
    }
}
impl<const N: usize> SM<u8> for ReadArray<N> {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.given {
            return None;
        }
        let mut did = false;
        let mut exhausted = false;
        while self.have < N && !exhausted && !self.given {
            match inputs.next() {
                Some(byte) => {
                    did = true;
                    match self.held.get_mut(self.have) {
                        Some(slot) => {
                            *slot = byte;
                            self.have = self.have.saturating_add(1);
                        }
                        None => {
                            self.out = Some(Err(Cut));
                            self.given = true;
                        }
                    }
                }
                None => exhausted = true,
            }
        }
        if self.have >= N && !self.given {
            self.out = Some(Ok(Fed::Last(self.held)));
            self.given = true;
            did = true;
        }
        if did { Some(now) } else { None }
    }
}
impl<const N: usize> Source<Result<Fed<[u8; N]>, Cut>> for ReadArray<N> {
    fn next(&mut self) -> Option<Result<Fed<[u8; N]>, Cut>> {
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
    Long,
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
impl<const DELIM: u8> SM<u8> for Until<DELIM> {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.given {
            return None;
        }
        let mut did = false;
        while let Some(byte) = inputs.next() {
            did = true;
            if byte == DELIM {
                self.out = Some(Ok(Fed::Last(Span {
                    start: 0,
                    end: self.len,
                })));
                self.given = true;
                break;
            }
            match self.len.checked_add(1) {
                Some(len) => self.len = len,
                None => {
                    self.out = Some(Err(LineError::Long));
                    self.given = true;
                    break;
                }
            }
        }
        if did { Some(now) } else { None }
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Part<X, Y> {
    First(X),
    Second(Y),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SeqError<A, B> {
    First(A),
    Second(B),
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
    pub const fn new(first: A, second: B) -> Self {
        Self {
            first,
            second,
            on_second: false,
            given: false,
            ended: false,
        }
    }
    pub const fn first(&self) -> &A {
        &self.first
    }
    pub const fn second(&self) -> &B {
        &self.second
    }
}
impl<A: Parse, B: Parse> SM<u8> for Seq<A, B> {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.given || self.ended {
            None
        } else if self.on_second {
            self.second.step(now, inputs)
        } else {
            self.first.step(now, inputs)
        }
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
            if self.ended {
                if let Err(error) = self.second.end() {
                    self.given = true;
                    return Some(Err(SeqError::Second(error)));
                }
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
            match self.first.next()? {
                Ok(fed) => {
                    self.on_second = fed.is_last();
                    Some(Ok(Fed::More(Part::First(fed.found()))))
                }
                Err(error) => {
                    self.given = true;
                    Some(Err(SeqError::First(error)))
                }
            }
        }
    }
}
impl<A: Parse, B: Parse> Parse for Seq<A, B> {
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
    Nth(usize, X),
    End,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RepeatError<E> {
    Item(E),
    Cut,
}

/// A fixed number of values, followed by an end marker.
#[derive(Clone, Copy, Debug)]
pub struct Repeat<P> {
    part: P,
    count: usize,
    done: usize,
    given: bool,
    end_ready: bool,
}
impl<P> Repeat<P> {
    pub const fn new(part: P, count: usize) -> Self {
        Self {
            part,
            count,
            done: 0,
            given: false,
            end_ready: false,
        }
    }
    pub const fn part(&self) -> &P {
        &self.part
    }
}
impl<P: Parse> SM<u8> for Repeat<P> {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.given || self.end_ready {
            return None;
        }
        if self.done >= self.count {
            self.end_ready = true;
            Some(now)
        } else {
            self.part.step(now, inputs)
        }
    }
}
impl<P: Parse> Source<Result<Fed<Item<P::Out>>, RepeatError<P::Error>>> for Repeat<P> {
    fn next(&mut self) -> Option<Result<Fed<Item<P::Out>>, RepeatError<P::Error>>> {
        if self.given {
            return None;
        }
        if self.end_ready {
            self.given = true;
            return Some(Ok(Fed::Last(Item::End)));
        }
        match self.part.next()? {
            Ok(fed) => {
                let nth = self.done;
                if fed.is_last() {
                    self.done = self.done.saturating_add(1);
                    self.part.reset();
                }
                Some(Ok(Fed::More(Item::Nth(nth, fed.found()))))
            }
            Err(error) => {
                self.given = true;
                Some(Err(RepeatError::Item(error)))
            }
        }
    }
}
impl<P: Parse> Parse for Repeat<P> {
    type Out = Item<P::Out>;
    type Error = RepeatError<P::Error>;
    fn end(&mut self) -> Result<(), Self::Error> {
        if self.given {
            return Ok(());
        }
        if self.done >= self.count {
            self.end_ready = true;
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
        self.end_ready = false;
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
