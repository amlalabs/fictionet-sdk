//! Fixed layouts with byte transitions, numeric fields and message spans.

use crate::view::{Name, Place, Value, View};

use core::convert::Infallible;
use core::fmt;
use core::marker::PhantomData;
#[doc(hidden)]
pub use fictionet_core::{Piece, SM, Source, Time};

use crate::emit::{Emit, PutArray, PutBytes, PutUint};
use crate::error::Flaw;
use crate::parse::{
    Borrowed, Bytewise, Endian, Fed, Number, Parse, ReadArray, Seq, Span, Uint, UintError,
    count_of, narrow, pull, rest,
};

impl From<UintError> for Flaw {
    fn from(found: UintError) -> Self {
        match found {
            UintError::Large => Self::Long,
            UintError::Cut => Self::Cut,
        }
    }
}

impl From<Infallible> for Flaw {
    fn from(never: Infallible) -> Self {
        match never {}
    }
}

/// A wire type: something a `layout!` field can carry. `layout!` implements
/// it for every struct and enum it writes, so a layout nests in another.
pub trait Layout<'a> {
    /// What a struct holds for a field of this type.
    type Value: Copy;
    /// Each way bytes can fail to be a value, or a value to be written.
    type Error: From<Flaw>;
    /// The state machine that reads one value.
    type Parser: Parse<Out = Self::Value, Error: Into<Self::Error>> + Bytewise;
    /// The state machine that writes one value. It borrows the bytes that
    /// payload spans are counted in.
    type Emitter: Emit;
    /// A value to hold a field's place until it is read.
    const EMPTY: Self::Value;

    /// A parser at the start of a value.
    fn parser() -> Self::Parser;

    /// An emitter with all of `value` left to write. The value's spans are
    /// counted in `bytes`. A value its parser would refuse is refused
    /// here, so the emitter cannot fail.
    ///
    /// # Errors
    ///
    /// Returns `Self::Error` for a value its parser would refuse. The wire
    /// types here give [`Flaw::Span`] when a span is outside `bytes`, and
    /// [`Flaw::Size`] when a value does not fit its field, such as a
    /// payload too long for its length or a list that does not hold its
    /// count of items. The rules a layout declares give errors of their
    /// own.
    fn emitter(value: &Self::Value, bytes: &'a [u8]) -> Result<Self::Emitter, Self::Error>;

    /// The count of bytes `value` is written in.
    fn size(value: &Self::Value) -> usize;

    /// The value with its spans counted from a point `by` bytes earlier.
    ///
    /// # Errors
    ///
    /// Returns [`Flaw::Long`] when a moved span would end past
    /// `usize::MAX`.
    fn shifted(value: Self::Value, by: usize) -> Result<Self::Value, Flaw>;

    /// Shows `value` to a output, as the field `name`. The value's first
    /// byte is at position `at`, and each field is placed by the sizes of
    /// the fields before it, so a value can be shown where it was read or
    /// where it will be written. The value's spans are counted in `bytes`.
    fn show<V: View>(value: &Self::Value, name: Name, at: usize, bytes: &[u8], output: &mut V);

    /// The value at the start of `bytes` and the count of bytes it takes,
    /// read straight from the slice: what the parser, from its start,
    /// gives on `bytes`. `None` leaves `bytes` to the parser: when they
    /// stop inside the value, when the parser would refuse it, and for a
    /// wire type that reads only through its parser.
    #[inline]
    #[must_use]
    fn read(bytes: &[u8]) -> Option<(Self::Value, usize)> {
        let _ = bytes;
        None
    }
}

/// The span of `size` bytes from position `at`.
#[doc(hidden)]
#[must_use]
pub const fn span_at(at: usize, size: usize) -> Span {
    Span {
        start: at,
        end: at.saturating_add(size),
    }
}

/// The bytes at `span` of `bytes`, as a output shows them.
fn payload(span: Span, bytes: &[u8]) -> Value<'_> {
    match span.of(bytes) {
        Some(payload) => Value::Bytes(payload),
        None => Value::Missing,
    }
}

impl<'a> Layout<'a> for u8 {
    type Value = Self;
    type Error = Flaw;
    type Parser = Uint<1, crate::parse::Be, Self>;
    type Emitter = PutUint<1, crate::parse::Be>;
    const EMPTY: Self = 0;

    fn parser() -> Self::Parser {
        Uint::new()
    }

    fn emitter(value: &Self, _: &'a [u8]) -> Result<Self::Emitter, Flaw> {
        Ok(PutUint::new(u64::from(*value)))
    }

    fn size(_: &Self) -> usize {
        1
    }

    fn shifted(value: Self, _: usize) -> Result<Self, Flaw> {
        Ok(value)
    }

    fn show<V: View>(value: &Self, name: Name, at: usize, _: &[u8], output: &mut V) {
        output.field(name, span_at(at, 1), Value::Number(u128::from(*value)));
    }

    #[inline]
    fn read(bytes: &[u8]) -> Option<(Self, usize)> {
        Uint::<1, crate::parse::Be, Self>::read(bytes)
    }
}

/// The wire type of a number `T` in byte order `E`. `layout!` writes it for
/// `u16 be` and the like.
#[derive(Debug)]
pub struct Int<T, E>(PhantomData<(T, E)>);

// The wire types below write out `Clone` rather than derive it: the
// translation has no definition of `clone` for `PhantomData`.
impl<T, E> Clone for Int<T, E> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T, E> Copy for Int<T, E> {}

macro_rules! ints {
    ($($ty:ty = $width:literal),*) => {$(
        impl<'a, E: Endian> Layout<'a> for Int<$ty, E> {
            type Value = $ty;
            type Error = Flaw;
            type Parser = Uint<$width, E, $ty>;
            type Emitter = PutUint<$width, E>;
            const EMPTY: $ty = 0;

            fn parser() -> Self::Parser {
                Uint::new()
            }

            fn emitter(value: &$ty, _: &'a [u8]) -> Result<Self::Emitter, Flaw> {
                Ok(PutUint::new(u64::from(*value)))
            }

            fn size(_: &$ty) -> usize {
                $width
            }

            fn shifted(value: $ty, _: usize) -> Result<$ty, Flaw> {
                Ok(value)
            }

            fn show<V: View>(value: &$ty, name: Name, at: usize, _: &[u8], output: &mut V) {
                output.field(name, span_at(at, $width), Value::Number(u128::from(*value)));
            }

            #[inline]
            fn read(bytes: &[u8]) -> Option<($ty, usize)> {
                Uint::<$width, E, $ty>::read(bytes)
            }
        }
    )*};
}
ints!(u16 = 2, u32 = 4, u64 = 8);

impl<'a, const N: usize> Layout<'a> for [u8; N] {
    type Value = [u8; N];
    type Error = Flaw;
    type Parser = ReadArray<N>;
    type Emitter = PutArray<N>;
    const EMPTY: [u8; N] = [0; N];

    fn parser() -> Self::Parser {
        ReadArray::new()
    }

    fn emitter(value: &[u8; N], _: &'a [u8]) -> Result<Self::Emitter, Flaw> {
        Ok(PutArray::new(*value))
    }

    fn size(_: &[u8; N]) -> usize {
        N
    }

    fn shifted(value: [u8; N], _: usize) -> Result<[u8; N], Flaw> {
        Ok(value)
    }

    fn show<V: View>(value: &[u8; N], name: Name, at: usize, _: &[u8], output: &mut V) {
        output.field(name, span_at(at, N), Value::Bytes(value));
    }

    #[inline]
    fn read(bytes: &[u8]) -> Option<([u8; N], usize)> {
        ReadArray::<N>::read(bytes)
    }
}

fn shifted_span(span: Span, by: usize) -> Result<Span, Flaw> {
    span.shifted(by).ok_or(Flaw::Long)
}

/// The wire type of bytes after their length, which has wire type `P`.
/// `layout!` writes it for `bytes(u8)` and the like.
#[derive(Debug)]
pub struct Prefixed<P>(PhantomData<P>);

impl<P> Clone for Prefixed<P> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<P> Copy for Prefixed<P> {}

/// The parser for [`Prefixed`]: it reads the length, then counts the bytes
/// past without keeping them, and gives their span.
pub struct Counted<P> {
    length: P,
    head: usize,
    count: usize,
    left: Option<usize>,
    given: bool,
    out: Option<Result<Fed<Span>, Flaw>>,
}

impl<P: Parse<Error: Into<Flaw>> + Bytewise> Counted<P>
where
    P::Out: Number,
{
    fn settle(&mut self) {
        if self.given {
            return;
        }
        if self.left.is_none()
            && let Some(found) = self.length.next()
        {
            match found {
                Ok(fed) => match fed {
                    Fed::Last(length) => {
                        if let Some(count) = count_of(length.wide()) {
                            self.count = count;
                            self.left = Some(count);
                        } else {
                            self.out = Some(Err(Flaw::Long));
                            self.given = true;
                        }
                    }
                    Fed::More(_) => {}
                },
                Err(failure) => {
                    self.out = Some(Err(failure.into()));
                    self.given = true;
                }
            }
        }
        if !self.given && matches!(self.left, Some(0)) {
            self.out = Some(match self.head.checked_add(self.count) {
                Some(end) => Ok(Fed::Last(Span {
                    start: self.head,
                    end,
                })),
                None => Err(Flaw::Long),
            });
            self.given = true;
        }
    }
}

impl<P: Parse<Error: Into<Flaw>> + Bytewise> Bytewise for Counted<P>
where
    P::Out: Number,
{
    fn full(&self) -> bool {
        self.given || matches!(self.left, Some(0)) || (self.left.is_none() && self.length.full())
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        match self.left {
            Some(left) => self.left = Some(left.saturating_sub(1)),
            None => self.length.byte(byte),
        }
        self.settle();
    }

    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full() {
            return 0;
        }
        match self.left {
            Some(left) => {
                let count = bytes.len().min(left);
                self.left = Some(left.saturating_sub(count));
                self.settle();
                count
            }
            None => 0,
        }
    }
}

impl<P: Parse<Error: Into<Flaw>> + Bytewise> SM<u8> for Counted<P>
where
    P::Out: Number,
{
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        pull(self, now, inputs)
    }
}
impl<P: Parse<Error: Into<Flaw>> + Bytewise> Source<Result<Fed<Span>, Flaw>> for Counted<P>
where
    P::Out: Number,
{
    fn next(&mut self) -> Option<Result<Fed<Span>, Flaw>> {
        self.settle();
        self.out.take()
    }
}
impl<P: Parse<Error: Into<Flaw>> + Bytewise> Parse for Counted<P>
where
    P::Out: Number,
{
    type Out = Span;
    type Error = Flaw;
    fn end(&mut self) -> Result<(), Flaw> {
        if self.given {
            Ok(())
        } else if self.left.is_some() {
            Err(Flaw::Cut)
        } else {
            self.length.end().map_err(|failure| failure.into())
        }
    }
    fn reset(&mut self) {
        self.length.reset();
        self.count = 0;
        self.left = None;
        self.given = false;
        self.out = None;
    }
    fn show<V: View>(&self, found: &Span, place: Place<'_>, output: &mut V) {
        show_prefixed(
            self.head,
            found,
            Name::Is("bytes"),
            place.fed,
            rest(place.input, place.fed),
            output,
        );
    }
}

impl<'a, P: Layout<'a, Error = Flaw>> Layout<'a> for Prefixed<P>
where
    P::Value: Number,
{
    type Value = Span;
    type Error = Flaw;
    type Parser = Counted<P::Parser>;
    type Emitter = Seq<P::Emitter, PutBytes<'a>>;
    const EMPTY: Span = Span::EMPTY;

    fn parser() -> Self::Parser {
        Counted {
            length: P::parser(),
            head: P::size(&P::EMPTY),
            count: 0,
            left: None,
            given: false,
            out: None,
        }
    }

    fn emitter(value: &Span, bytes: &'a [u8]) -> Result<Self::Emitter, Flaw> {
        let Some(payload) = value.of(bytes) else {
            return Err(Flaw::Span);
        };
        let Some(length) = narrow::<P::Value>(payload.len() as u64) else {
            return Err(Flaw::Size);
        };
        match P::emitter(&length, bytes) {
            Ok(head) => Ok(Seq::new(head, PutBytes::new(payload))),
            Err(failure) => Err(failure),
        }
    }

    fn size(value: &Span) -> usize {
        P::size(&P::EMPTY).saturating_add(value.len())
    }

    fn shifted(value: Span, by: usize) -> Result<Span, Flaw> {
        shifted_span(value, by)
    }

    /// A group of two fields: the length, then the bytes.
    fn show<V: View>(value: &Self::Value, name: Name, at: usize, bytes: &[u8], output: &mut V) {
        show_prefixed(P::size(&P::EMPTY), value, name, at, bytes, output);
    }
}

fn show_prefixed<V: View>(
    head: usize,
    value: &Span,
    name: Name,
    at: usize,
    bytes: &[u8],
    output: &mut V,
) {
    output.open(name, span_at(at, head.saturating_add(value.len())));
    output.field(
        Name::Is("length"),
        span_at(at, head),
        Value::Number(value.len() as u128),
    );
    output.field(
        Name::Is("bytes"),
        span_at(at.saturating_add(head), value.len()),
        payload(*value, bytes),
    );
    output.close();
}
/// The wire type of every byte to the end. `layout!` writes it for `bytes`.
#[derive(Clone, Copy, Debug)]
pub struct ToEnd;

/// The parser for [`ToEnd`]: it counts every byte past without keeping it,
/// and gives their span when the input ends.
#[derive(Clone, Copy, Debug)]
pub struct Tail {
    len: usize,
    given: bool,
    out: Option<Result<Fed<Span>, Flaw>>,
}
impl Bytewise for Tail {
    fn full(&self) -> bool {
        self.given
    }

    fn byte(&mut self, _: u8) {
        if self.full() {
            return;
        }
        if let Some(len) = self.len.checked_add(1) {
            self.len = len;
        } else {
            self.out = Some(Err(Flaw::Long));
            self.given = true;
        }
    }

    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full() {
            return 0;
        }
        let count = bytes.len().min(usize::MAX.saturating_sub(self.len));
        self.len = self.len.saturating_add(count);
        count
    }
}

impl SM<u8> for Tail {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Span>, Flaw>> for Tail {
    fn next(&mut self) -> Option<Result<Fed<Span>, Flaw>> {
        self.out.take()
    }
}
impl Parse for Tail {
    type Out = Span;
    type Error = Flaw;
    fn end(&mut self) -> Result<(), Flaw> {
        if !self.given {
            self.out = Some(Ok(Fed::Last(Span {
                start: 0,
                end: self.len,
            })));
            self.given = true;
        }
        Ok(())
    }
    fn reset(&mut self) {
        self.len = 0;
        self.given = false;
        self.out = None;
    }
    fn show<V: View>(&self, found: &Span, place: Place<'_>, output: &mut V) {
        ToEnd::show_fields(
            found,
            Name::Is("bytes"),
            place.fed,
            rest(place.input, place.fed),
            output,
        );
    }
}

impl<'a> Layout<'a> for ToEnd {
    type Value = Span;
    type Error = Flaw;
    type Parser = Tail;
    type Emitter = PutBytes<'a>;
    const EMPTY: Span = Span::EMPTY;

    fn parser() -> Tail {
        Tail {
            len: 0,
            given: false,
            out: None,
        }
    }

    fn emitter(value: &Span, bytes: &'a [u8]) -> Result<PutBytes<'a>, Flaw> {
        Ok(PutBytes::new(value.of(bytes).ok_or(Flaw::Span)?))
    }

    fn size(value: &Span) -> usize {
        value.len()
    }

    fn shifted(value: Span, by: usize) -> Result<Span, Flaw> {
        shifted_span(value, by)
    }

    fn show<V: View>(value: &Self::Value, name: Name, at: usize, bytes: &[u8], output: &mut V) {
        Self::show_fields(value, name, at, bytes, output);
    }
}

impl ToEnd {
    fn show_fields<V: View>(value: &Span, name: Name, at: usize, bytes: &[u8], output: &mut V) {
        output.field(name, span_at(at, value.len()), payload(*value, bytes));
    }
}
/// The wire type of one `T` after another. `layout!` writes it for
/// `list(T)` and `list(T; count)`.
#[derive(Debug)]
pub struct ListOf<T>(PhantomData<T>);

impl<T> Clone for ListOf<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for ListOf<T> {}

/// A list of values of wire type `T`: where its bytes are in the message,
/// and how many values they hold. The values are read from the bytes with
/// [`List::items`].
pub struct List<T> {
    /// The bytes of every value, counted from the first byte of the
    /// outermost message.
    pub span: Span,
    /// The count of values.
    pub count: usize,
    item: PhantomData<T>,
}

impl<T> List<T> {
    /// A list of no values.
    pub const EMPTY: Self = Self::new(Span::EMPTY, 0);

    /// The list of `count` values whose bytes are at `span`.
    #[must_use]
    pub const fn new(span: Span, count: usize) -> Self {
        Self {
            span,
            count,
            item: PhantomData,
        }
    }
}

impl<T: Layout<'static>> List<T> {
    /// The values, read from `bytes`, which the list's span is counted in.
    #[must_use]
    pub fn items<'a>(&self, bytes: &'a [u8]) -> Items<'a, T, T::Parser> {
        Items {
            parser: T::parser(),
            item: PhantomData,
            rest: match self.span.of(bytes) {
                Some(items) => items,
                None => &[],
            },
            at: self.span.start,
            left: self.count,
        }
    }
}

impl<T> Clone for List<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for List<T> {}

impl<T> PartialEq for List<T> {
    fn eq(&self, other: &Self) -> bool {
        self.span == other.span && self.count == other.count
    }
}

impl<T> Eq for List<T> {}

impl<T> fmt::Debug for List<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        #[derive(Debug)]
        #[expect(dead_code, reason = "Fields are read by the derived formatter.")]
        struct List {
            span: Span,
            count: usize,
        }
        List {
            span: self.span,
            count: self.count,
        }
        .fmt(f)
    }
}

/// The values of a [`List`], read one at a time from its bytes. It stops
/// early if the bytes are not the ones the list was read from.
pub struct Items<'a, T, P> {
    parser: P,
    item: PhantomData<T>,
    rest: &'a [u8],
    at: usize,
    left: usize,
}

impl<T: Layout<'static>> Iterator for Items<'_, T, T::Parser> {
    type Item = T::Value;
    fn next(&mut self) -> Option<T::Value> {
        let Some(left) = self.left.checked_sub(1) else {
            return None;
        };
        self.left = left;
        if let Some((value, used)) = T::read(self.rest) {
            let Ok(value) = T::shifted(value, self.at) else {
                return None;
            };
            self.rest = rest(self.rest, used);
            let Some(at) = self.at.checked_add(used) else {
                return None;
            };
            self.at = at;
            return Some(value);
        }
        self.parser.reset();
        let mut piece = Piece::new(Borrowed(self.rest));
        self.parser.step(Time(0), &mut piece);
        let out = if let Some(out) = self.parser.next() {
            out
        } else {
            match self.parser.end() {
                Ok(()) => {}
                Err(_) => return None,
            }
            let Some(out) = self.parser.next() else {
                return None;
            };
            out
        };
        let Ok(Fed::Last(value)) = out else {
            return None;
        };
        let used = piece.start();
        let Ok(value) = T::shifted(value, self.at) else {
            return None;
        };
        self.rest = rest(self.rest, used);
        let Some(at) = self.at.checked_add(used) else {
            return None;
        };
        self.at = at;
        Some(value)
    }
}

/// Counts list items and their positions without retaining their bytes.
pub struct Listed<T, P, E> {
    part: P,
    count: Option<usize>,
    done: usize,
    used: usize,
    inside: usize,
    given: bool,
    out: Option<Result<Fed<List<T>>, E>>,
}
impl<T: Layout<'static>> Listed<T, T::Parser, T::Error> {
    /// Sets how many items the list holds, so the parser stops after that
    /// many. Without a count it reads items until the input ends.
    /// `layout!` calls it with the value of the field that holds the count.
    pub const fn set_count(&mut self, count: usize) {
        self.count = Some(count);
    }
    fn finish(&mut self) {
        self.given = true;
        self.out = Some(Ok(Fed::Last(List::new(
            Span {
                start: 0,
                end: self.used,
            },
            self.done,
        ))));
    }
    fn settle(&mut self) -> Result<(), T::Error> {
        let mut settling = true;
        let mut result = Ok(());
        while settling && result.is_ok() {
            if self.count.is_some_and(|count| self.done >= count) {
                self.finish();
                settling = false;
            } else if !self.part.full() {
                settling = false;
            } else {
                match self.part.next() {
                    Some(found) => match found {
                        Ok(fed) => match fed {
                            Fed::Last(_) => {
                                if self.inside == 0 {
                                    result = Err(Flaw::Empty.into());
                                } else {
                                    match self.done.checked_add(1) {
                                        Some(done) => {
                                            self.done = done;
                                            self.inside = 0;
                                            self.part.reset();
                                        }
                                        None => result = Err(Flaw::Long.into()),
                                    }
                                }
                            }
                            Fed::More(_) => settling = false,
                        },
                        Err(failure) => result = Err(failure.into()),
                    },
                    None => settling = false,
                }
            }
        }
        result
    }
}
impl<T: Layout<'static>> Bytewise for Listed<T, T::Parser, T::Error> {
    fn full(&self) -> bool {
        self.given || self.count.is_some_and(|count| self.done >= count) || self.part.full()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        self.part.byte(byte);
        if let (Some(used), Some(inside)) = (self.used.checked_add(1), self.inside.checked_add(1)) {
            self.used = used;
            self.inside = inside;
            if let Err(error) = self.settle() {
                self.out = Some(Err(error));
                self.given = true;
            }
        } else {
            self.out = Some(Err(Flaw::Long.into()));
            self.given = true;
        }
    }

    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full() {
            return 0;
        }
        let available = bytes
            .len()
            .min(usize::MAX.saturating_sub(self.used))
            .min(usize::MAX.saturating_sub(self.inside));
        let Some(bytes) = bytes.get(..available) else {
            return 0;
        };
        let count = self.part.run(bytes);
        if count != 0 {
            self.used = self.used.saturating_add(count);
            self.inside = self.inside.saturating_add(count);
            if let Err(error) = self.settle() {
                self.given = true;
                self.out = Some(Err(error));
            }
        }
        count
    }
}

impl<T: Layout<'static>> SM<u8> for Listed<T, T::Parser, T::Error> {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        pull(self, now, inputs)
    }
}
impl<T: Layout<'static>> Source<Result<Fed<List<T>>, T::Error>> for Listed<T, T::Parser, T::Error> {
    fn next(&mut self) -> Option<Result<Fed<List<T>>, T::Error>> {
        if !self.given
            && let Err(error) = self.settle()
        {
            self.out = Some(Err(error));
            self.given = true;
        }
        self.out.take()
    }
}
impl<T: Layout<'static>> Parse for Listed<T, T::Parser, T::Error> {
    type Out = List<T>;
    type Error = T::Error;
    fn end(&mut self) -> Result<(), T::Error> {
        if self.given {
            return Ok(());
        }
        self.settle()?;
        if self.given {
            return Ok(());
        }
        if self.inside != 0 {
            self.part.end().map_err(|failure| failure.into())?;
            match self.part.next() {
                Some(found) => match found {
                    Ok(fed) => match fed {
                        Fed::Last(_) => {
                            self.done = self.done.checked_add(1).ok_or(Flaw::Long)?;
                            self.inside = 0;
                        }
                        Fed::More(_) => return Err(Flaw::Cut.into()),
                    },
                    Err(failure) => return Err(failure.into()),
                },
                None => return Err(Flaw::Cut.into()),
            }
        }
        match self.count {
            Some(count) if self.done < count => {
                if self.used == 0 {
                    Ok(())
                } else {
                    Err(Flaw::Cut.into())
                }
            }
            _ => {
                self.finish();
                Ok(())
            }
        }
    }
    fn reset(&mut self) {
        self.part.reset();
        self.count = None;
        self.done = 0;
        self.used = 0;
        self.inside = 0;
        self.given = false;
        self.out = None;
    }
    fn show<V: View>(&self, found: &Self::Out, place: Place<'_>, output: &mut V) {
        ListOf::<T>::show_fields(
            found,
            Name::Is("list"),
            place.fed,
            rest(place.input, place.fed),
            output,
        );
    }
}

impl<'a, T: Layout<'static>> Layout<'a> for ListOf<T> {
    type Value = List<T>;
    type Error = T::Error;
    type Parser = Listed<T, T::Parser, T::Error>;
    type Emitter = PutBytes<'a>;
    const EMPTY: List<T> = List::EMPTY;

    fn parser() -> Listed<T, T::Parser, T::Error> {
        Listed {
            part: <T as Layout<'static>>::parser(),
            count: None,
            done: 0,
            used: 0,
            inside: 0,
            given: false,
            out: None,
        }
    }

    /// The bytes at the list's span are written as they are, after a check
    /// that they hold the list's count of values and nothing else.
    fn emitter(value: &List<T>, bytes: &'a [u8]) -> Result<PutBytes<'a>, T::Error> {
        let items = value.span.of(bytes).ok_or(Flaw::Span)?;
        let mut parser = Self::parser();
        let mut piece = Piece::new(Borrowed(items));
        parser.step(Time(0), &mut piece);
        parser.end()?;
        match parser.next() {
            Some(found) => match found {
                Ok(fed) => match fed {
                    Fed::Last(list) => {
                        if piece.is_empty() && list.count == value.count {
                            Ok(PutBytes::new(items))
                        } else {
                            Err(Flaw::Size.into())
                        }
                    }
                    Fed::More(_) => Err(Flaw::Size.into()),
                },
                Err(failure) => Err(failure),
            },
            None => Err(Flaw::Size.into()),
        }
    }

    fn size(value: &List<T>) -> usize {
        value.span.len()
    }

    fn shifted(value: List<T>, by: usize) -> Result<List<T>, Flaw> {
        Ok(List::new(shifted_span(value.span, by)?, value.count))
    }

    /// A group with each value inside it, named by its place.
    fn show<V: View>(value: &Self::Value, name: Name, at: usize, bytes: &[u8], output: &mut V) {
        Self::show_fields(value, name, at, bytes, output);
    }
}

impl<T: Layout<'static>> ListOf<T> {
    fn show_fields<V: View>(value: &List<T>, name: Name, at: usize, bytes: &[u8], output: &mut V) {
        output.open(name, span_at(at, value.span.len()));
        let mut at = at;
        for (nth, item) in value.items(bytes).enumerate() {
            T::show(&item, Name::Nth(nth), at, bytes, output);
            at = at.saturating_add(T::size(&item));
        }
        output.close();
    }
}
/// Gives a field's parser the bytes it may take: no more than `limit`, and
/// no more than a message of `used` bytes has room for. `layout!` uses it.
#[doc(hidden)]
pub fn run_part<P: Bytewise>(part: &mut P, bytes: &[u8], used: usize, limit: usize) -> usize {
    let available = bytes.len().min(usize::MAX.saturating_sub(used)).min(limit);
    match bytes.get(..available) {
        Some(bytes) => part.run(bytes),
        None => 0,
    }
}

/// Why a field has no value to give: its parser refused the bytes, or the
/// bytes stopped. `layout!` uses it.
#[doc(hidden)]
pub enum Stop<E> {
    Part(E),
    Flaw(Flaw),
}

/// The value a field's parser has to give, or `None` while more bytes can
/// come. `ending` says the input is over, `boundary` that the length
/// covering the field is spent, and `untouched` that the message has had
/// no byte at all. `layout!` uses it.
#[doc(hidden)]
pub fn take<T: Layout<'static>>(
    part: &mut T::Parser,
    ending: bool,
    boundary: bool,
    untouched: bool,
) -> Result<Option<T::Value>, Stop<T::Error>> {
    let closing = ending | boundary;
    if closing {
        match part.end() {
            Ok(()) => {}
            Err(failure) => return Err(Stop::Part(failure.into())),
        }
    }
    if let Some(found) = part.next() {
        match found {
            Ok(fed) => match fed {
                Fed::Last(found) => return Ok(Some(found)),
                Fed::More(_) => {}
            },
            Err(failure) => return Err(Stop::Part(failure.into())),
        }
    }
    if !closing | (untouched & !boundary) {
        Ok(None)
    } else if boundary {
        Err(Stop::Flaw(Flaw::Short))
    } else {
        Err(Stop::Flaw(Flaw::Cut))
    }
}

/// The value a field's or a choice's parser has to give, its spans
/// counted from `base`, or `None` while more bytes can come. `ending`,
/// `boundary` and `untouched` are as [`take`] has them. Either failure is
/// the layout's. `layout!` uses it.
#[doc(hidden)]
pub fn field<T: Layout<'static>, E: From<T::Error> + From<Flaw>>(
    part: &mut T::Parser,
    ending: bool,
    boundary: bool,
    untouched: bool,
    base: usize,
) -> Result<Option<T::Value>, E> {
    let found = match take::<T>(part, ending, boundary, untouched) {
        Ok(found) => found,
        Err(stop) => {
            return match stop {
                Stop::Flaw(flaw) => Err(E::from(flaw)),
                Stop::Part(failure) => Err(E::from(failure)),
            };
        }
    };
    let Some(found) = found else { return Ok(None) };
    match T::shifted(found, base) {
        Ok(found) => Ok(Some(found)),
        Err(flaw) => Err(E::from(flaw)),
    }
}

/// The emitter of a tagged choice: the tag's, then the choice's. Either
/// one's failure is the choice's. `layout!` uses it.
#[doc(hidden)]
pub fn tagged<'a, G: Layout<'a>, T: Layout<'a>, E: From<G::Error> + From<T::Error>>(
    tag: &G::Value,
    value: &T::Value,
    bytes: &'a [u8],
) -> Result<Seq<G::Emitter, T::Emitter>, E> {
    let choice = match T::emitter(value, bytes) {
        Ok(choice) => choice,
        Err(failure) => return Err(E::from(failure)),
    };
    match G::emitter(tag, bytes) {
        Ok(tag) => Ok(Seq::new(tag, choice)),
        Err(failure) => Err(E::from(failure)),
    }
}

/// The parsers of a struct layout's fields, as nested pairs: `(A, (B, ()))`,
/// the way an emitter is `Seq<A, Seq<B, C>>`. Each method acts on the
/// parser at place `at`. `layout!` uses it.
#[doc(hidden)]
pub trait Parts {
    /// Whether the parser at `at` is full. There is no parser past the last.
    fn full_at(&self, at: usize) -> bool;
    /// Gives one byte to the parser at `at`.
    fn byte_at(&mut self, at: usize, byte: u8);
    /// Gives the parser at `at` what [`run_part`] allows of `bytes`.
    fn run_at(&mut self, at: usize, bytes: &[u8], used: usize, limit: usize) -> usize;
    /// Every parser back at its start.
    fn reset(&mut self);
}

impl Parts for () {
    fn full_at(&self, _: usize) -> bool {
        false
    }

    fn byte_at(&mut self, _: usize, _: u8) {}

    fn run_at(&mut self, _: usize, _: &[u8], _: usize, _: usize) -> usize {
        0
    }

    fn reset(&mut self) {}
}

impl<A: Parse + Bytewise, B: Parts> Parts for (A, B) {
    fn full_at(&self, at: usize) -> bool {
        match at.checked_sub(1) {
            None => self.0.full(),
            Some(at) => self.1.full_at(at),
        }
    }

    fn byte_at(&mut self, at: usize, byte: u8) {
        match at.checked_sub(1) {
            None => self.0.byte(byte),
            Some(at) => self.1.byte_at(at, byte),
        }
    }

    fn run_at(&mut self, at: usize, bytes: &[u8], used: usize, limit: usize) -> usize {
        match at.checked_sub(1) {
            None => run_part(&mut self.0, bytes, used, limit),
            Some(at) => self.1.run_at(at, bytes, used, limit),
        }
    }

    fn reset(&mut self) {
        self.0.reset();
        self.1.reset();
    }
}

/// Where [`Wires::show`] is in a struct layout's fields: the field names,
/// the place `nth` of the field being shown, and the bits of `opens` and
/// `covered` from that field on.
#[doc(hidden)]
pub struct FieldPlace<'a> {
    /// The names of the fields, in order.
    pub names: &'a [&'static str],
    /// The place of the field being shown.
    pub nth: usize,
    /// A bit for each field from this one on: whether it is a length.
    pub opens: u64,
    /// A bit for each field from this one on: whether a length covers it.
    pub covered: u64,
}

impl FieldPlace<'_> {
    /// The place of the field after this one.
    const fn next(&self) -> Self {
        Self {
            names: self.names,
            nth: self.nth.saturating_add(1),
            opens: self.opens >> 1,
            covered: self.covered >> 1,
        }
    }
}

/// The wire types of a struct layout's fields, as nested pairs: `(A, (B,
/// ()))`. A value of each, the lengths among them, is `Values`. `opens`
/// and `covered` hold a bit for each
/// field, the first field in bit 0: whether it is a length, and whether a
/// length covers it. `layout!` uses it.
#[doc(hidden)]
pub trait Wires {
    type Values: Copy;
    /// A value to hold each field's place until it is read.
    const EMPTY: Self::Values;

    /// The count of bytes the values are written in.
    fn size(values: &Self::Values) -> usize;

    /// The count of bytes of the first values that a length covers: those
    /// up to the first clear bit of `covered`.
    fn covered(values: &Self::Values, covered: u64) -> usize;

    /// What the length at place `at` covers.
    fn length(values: &Self::Values, at: usize, covered: u64) -> usize;

    /// Each value with its spans counted from a point `by` bytes earlier.
    fn shifted(values: Self::Values, by: usize) -> Result<Self::Values, Flaw>;

    /// Each value read straight from the slice, the first at position `at`
    /// of `bytes`, each moved to where it starts; and the position after the
    /// last. `None` when a value gives none.
    fn read(bytes: &[u8], at: usize) -> Option<(Self::Values, usize)>;

    /// Shows each value, the first at position `at` and named as `fields`
    /// says. A length shows the size of what it covers.
    fn show<V: View>(
        values: &Self::Values,
        fields: &FieldPlace<'_>,
        at: usize,
        bytes: &[u8],
        output: &mut V,
    );
}

impl Wires for () {
    type Values = ();
    const EMPTY: () = ();

    fn size((): &()) -> usize {
        0
    }

    fn covered((): &(), _: u64) -> usize {
        0
    }

    fn length((): &(), _: usize, _: u64) -> usize {
        0
    }

    fn shifted((): (), _: usize) -> Result<(), Flaw> {
        Ok(())
    }

    #[inline]
    fn read(_: &[u8], at: usize) -> Option<((), usize)> {
        Some(((), at))
    }

    fn show<V: View>((): &(), _: &FieldPlace<'_>, _: usize, _: &[u8], _: &mut V) {}
}

impl<W: Layout<'static>, R: Wires> Wires for (W, R) {
    type Values = (W::Value, R::Values);
    const EMPTY: Self::Values = (<W as Layout<'static>>::EMPTY, R::EMPTY);

    fn size(values: &Self::Values) -> usize {
        <W as Layout<'static>>::size(&values.0).saturating_add(R::size(&values.1))
    }

    fn covered(values: &Self::Values, covered: u64) -> usize {
        if covered & 1 == 0 {
            return 0;
        }
        <W as Layout<'static>>::size(&values.0).saturating_add(R::covered(&values.1, covered >> 1))
    }

    fn length(values: &Self::Values, at: usize, covered: u64) -> usize {
        match at.checked_sub(1) {
            None => R::covered(&values.1, covered >> 1),
            Some(at) => R::length(&values.1, at, covered >> 1),
        }
    }

    fn shifted(values: Self::Values, by: usize) -> Result<Self::Values, Flaw> {
        let first = match <W as Layout<'static>>::shifted(values.0, by) {
            Ok(first) => first,
            Err(flaw) => return Err(flaw),
        };
        match R::shifted(values.1, by) {
            Ok(rest) => Ok((first, rest)),
            Err(flaw) => Err(flaw),
        }
    }

    #[inline]
    fn read(bytes: &[u8], at: usize) -> Option<(Self::Values, usize)> {
        let Some((found, size)) = <W as Layout<'static>>::read(rest(bytes, at)) else {
            return None;
        };
        let Ok(found) = <W as Layout<'static>>::shifted(found, at) else {
            return None;
        };
        let Some(next) = at.checked_add(size) else {
            return None;
        };
        let Some((others, end)) = R::read(bytes, next) else {
            return None;
        };
        Some(((found, others), end))
    }

    fn show<V: View>(
        values: &Self::Values,
        fields: &FieldPlace<'_>,
        at: usize,
        bytes: &[u8],
        output: &mut V,
    ) {
        let name = field_name(fields.names, fields.nth);
        let size = <W as Layout<'static>>::size(&values.0);
        let next = fields.next();
        let after = at.saturating_add(size);
        if fields.opens & 1 != 0 {
            let length = R::covered(&values.1, next.covered);
            output.field(name, span_at(at, size), Value::Number(length as u128));
            return R::show(&values.1, &next, after, bytes, output);
        }
        <W as Layout<'static>>::show(&values.0, name, at, bytes, output);
        R::show(&values.1, &next, after, bytes, output);
    }
}

/// The name at place `nth` of `names`, or the place itself.
fn field_name(names: &[&'static str], nth: usize) -> Name {
    match names.get(nth) {
        Some(&name) => Name::Is(name),
        None => Name::Nth(nth),
    }
}

/// The emitter of a struct layout's fields: each field's, one after
/// another, as `Seq<A, Seq<B, C>>`. Any field's failure is the struct's.
/// `layout!` uses it.
#[doc(hidden)]
pub trait Emits<'a, E> {
    type Values;
    type Emitter: Emit;

    fn emitter(values: &Self::Values, bytes: &'a [u8]) -> Result<Self::Emitter, E>;
}

impl<'a, E: From<W::Error>, W: Layout<'a>> Emits<'a, E> for (W, ()) {
    type Values = (W::Value, ());
    type Emitter = W::Emitter;

    fn emitter(values: &Self::Values, bytes: &'a [u8]) -> Result<W::Emitter, E> {
        match W::emitter(&values.0, bytes) {
            Ok(emitter) => Ok(emitter),
            Err(failure) => Err(E::from(failure)),
        }
    }
}

impl<'a, E: From<W::Error>, W: Layout<'a>, X, R> Emits<'a, E> for (W, (X, R))
where
    (X, R): Emits<'a, E>,
{
    type Values = (W::Value, <(X, R) as Emits<'a, E>>::Values);
    type Emitter = Seq<W::Emitter, <(X, R) as Emits<'a, E>>::Emitter>;

    fn emitter(values: &Self::Values, bytes: &'a [u8]) -> Result<Self::Emitter, E> {
        let first = match W::emitter(&values.0, bytes) {
            Ok(emitter) => emitter,
            Err(failure) => return Err(E::from(failure)),
        };
        match <(X, R) as Emits<'a, E>>::emitter(&values.1, bytes) {
            Ok(rest) => Ok(Seq::new(first, rest)),
            Err(error) => Err(error),
        }
    }
}

/// The values of a struct layout's fields, the lengths among them.
#[doc(hidden)]
pub type Values<F> = <<F as Writes>::Wires as Wires>::Values;

/// What the parser of a struct layout needs of it: the fields read so far,
/// their parsers, which fields a length covers, and what each field does
/// when it arrives. `layout!` implements it for each struct, and
/// [`Record`] is the parser of every one. Each type here is named by the
/// layout, so a parser's type stays short however deep layouts nest.
#[doc(hidden)]
pub trait Fields: Sized {
    type Error: From<Flaw>;
    /// Every field read so far, the lengths among them.
    type Seen: Copy;
    /// The fields' parsers.
    type Parts: Parts;
    /// One past the last field: the value has been given.
    const DONE: usize;
    /// Bit `at` is set when a length covers the field at place `at`.
    const COVERED: u64;
    /// No field read yet.
    const NOTHING: Self::Seen;

    /// A parser at the start of each field.
    fn parts() -> Self::Parts;

    /// Settles the field at `record.at` if its parser has a value: places
    /// its spans, checks its rules and moves on. `Ok(false)` while the
    /// field waits for more bytes.
    fn settle_field(record: &mut Record<Self>, ending: bool) -> Result<bool, Self::Error>;

    /// The struct the fields read make.
    fn value(seen: &Self::Seen) -> Self;
}

/// What writing and showing a struct layout need of it: the wire types of
/// its fields, which are lengths, and their names. `layout!` implements it
/// for each struct.
#[doc(hidden)]
pub trait Writes: Fields {
    type Wires: Wires;
    /// Bit `at` is set when the field at place `at` is a length.
    const OPENS: u64;
    /// The struct's name, and each field's, as an output shows them.
    const NAME: &'static str;
    const NAMES: &'static [&'static str];

    /// The struct the values make.
    fn from_values(values: &Values<Self>) -> Self;

    /// The struct's fields, each length empty.
    fn values(value: &Self) -> Values<Self>;
}

/// The count of bytes a struct layout is written in.
#[doc(hidden)]
pub fn record_size<F: Writes>(value: &F) -> usize {
    F::Wires::size(&F::values(value))
}

/// A struct layout with its spans counted from a point `by` bytes earlier.
#[doc(hidden)]
pub fn record_shifted<F: Writes>(value: &F, by: usize) -> Result<F, Flaw> {
    let values = F::Wires::shifted(F::values(value), by)?;
    Ok(F::from_values(&values))
}

/// Shows a struct layout as [`Layout::show`] does: a group with each field
/// inside it, the lengths among them, in the order they are on the wire.
#[doc(hidden)]
pub fn record_show<F: Writes, V: View>(
    value: &F,
    name: Name,
    at: usize,
    bytes: &[u8],
    output: &mut V,
) {
    let values = F::values(value);
    output.open(name, span_at(at, F::Wires::size(&values)));
    let fields = FieldPlace {
        names: F::NAMES,
        nth: 0,
        opens: F::OPENS,
        covered: F::COVERED,
    };
    F::Wires::show(&values, &fields, at, bytes, output);
    output.close();
}

/// Reads one field after another: the parser of every struct layout. `at`
/// is the field being read, `used` the bytes of the message read so far,
/// `base` where the field being read began, and `left` the bytes still to
/// come of the length that covers it. `layout!` uses it.
#[doc(hidden)]
pub struct Record<F: Fields> {
    pub at: usize,
    pub used: usize,
    pub base: usize,
    pub left: usize,
    pub seen: F::Seen,
    pub parts: F::Parts,
    out: Option<Result<Fed<F>, F::Error>>,
}

impl<F: Fields> Record<F> {
    /// A parser at the start of a struct.
    #[must_use]
    pub fn new() -> Self {
        let mut record = Self {
            at: 0,
            used: 0,
            base: 0,
            left: 0,
            seen: F::NOTHING,
            parts: F::parts(),
            out: None,
        };
        record.settle_pending();
        record
    }
}

impl<F: Fields> Default for Record<F> {
    fn default() -> Self {
        Self::new()
    }
}

impl<F: Fields> Record<F> {
    fn settle_pending(&mut self) {
        if let Err(error) = self.settle(false) {
            self.at = F::DONE;
            self.out = Some(Err(error));
        }
    }

    /// Whether a length covers the field being read.
    const fn covered(&self) -> bool {
        if self.at < 64 {
            F::COVERED >> self.at & 1 != 0
        } else {
            false
        }
    }

    fn settle(&mut self, ending: bool) -> Result<(), F::Error> {
        if self.at >= F::DONE {
            return Ok(());
        }
        let mut advancing = true;
        let mut result = Ok(());
        while self.at < F::DONE && advancing && result.is_ok() {
            match F::settle_field(self, ending) {
                Ok(moved) => advancing = moved,
                Err(error) => result = Err(error),
            }
        }
        result?;
        if self.at == F::DONE {
            self.out = Some(Ok(Fed::Last(F::value(&self.seen))));
        }
        Ok(())
    }

    /// One transition on the next message byte.
    fn advance_byte(&mut self, byte: u8) -> Result<(), F::Error> {
        if self.at >= F::DONE {
            return Ok(());
        }
        if self.parts.full_at(self.at) {
            return Err(Flaw::Empty.into());
        }
        self.parts.byte_at(self.at, byte);
        let spent = usize::from(self.covered());
        self.fed(spent)
    }

    /// A field took one byte, `spent` of it from the length that covers
    /// the field.
    fn fed(&mut self, spent: usize) -> Result<(), F::Error> {
        match self.used.checked_add(1) {
            Some(used) => self.used = used,
            None => return Err(Flaw::Long.into()),
        }
        self.left = self.left.saturating_sub(spent);
        self.settle(false)
    }

    /// Gives the field being read what it takes of `bytes` at once, and
    /// settles it.
    #[inline]
    fn run_field(&mut self, bytes: &[u8]) -> usize {
        if self.full() {
            return 0;
        }
        let covered = self.covered();
        let limit = if covered { self.left } else { usize::MAX };
        let count = self.parts.run_at(self.at, bytes, self.used, limit);
        if count == 0 {
            return 0;
        }
        let spent = if covered { count } else { 0 };
        self.ran(count, spent)
    }

    /// A field took `count` bytes, `spent` of them from the length that
    /// covers the field.
    fn ran(&mut self, count: usize, spent: usize) -> usize {
        self.used = self.used.saturating_add(count);
        self.left = self.left.saturating_sub(spent);
        self.settle_pending();
        count
    }
}

impl<F: Fields> Bytewise for Record<F> {
    fn full(&self) -> bool {
        if self.at >= F::DONE {
            return true;
        }
        if self.out.is_some() {
            return true;
        }
        self.parts.full_at(self.at)
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        if let Err(error) = self.advance_byte(byte) {
            self.at = F::DONE;
            self.out = Some(Err(error));
        }
    }

    fn run(&mut self, bytes: &[u8]) -> usize {
        let mut taken = 0usize;
        let mut going = true;
        while going {
            let count = self.run_field(rest(bytes, taken));
            taken = taken.saturating_add(count);
            going = count != 0;
        }
        taken
    }
}

impl<F: Fields> SM<u8> for Record<F> {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        pull(self, now, inputs)
    }
}

impl<F: Fields> Source<Result<Fed<F>, F::Error>> for Record<F> {
    fn next(&mut self) -> Option<Result<Fed<F>, F::Error>> {
        if self.out.is_none() {
            self.settle_pending();
        }
        self.out.take()
    }
}

impl<F: Writes> Parse for Record<F> {
    type Out = F;
    type Error = F::Error;

    fn end(&mut self) -> Result<(), F::Error> {
        self.settle(true)
    }

    fn reset(&mut self) {
        self.at = 0;
        self.used = 0;
        self.base = 0;
        self.left = 0;
        self.seen = F::NOTHING;
        self.out = None;
        self.parts.reset();
        self.settle_pending();
    }

    fn show<V: View>(&self, found: &F, place: Place<'_>, output: &mut V) {
        record_show(
            found,
            Name::Is(F::NAME),
            place.fed,
            rest(place.input, place.fed),
            output,
        );
    }
}

/// Shows one choice of a tagged choice as [`Layout::show`] does: a group of
/// two, the tag as it is on the wire, then the choice, under the choice's
/// name. `layout!` uses it.
#[doc(hidden)]
pub fn choice_show<T: Layout<'static, Value: Into<u128>>, W: Layout<'static>, V: View>(
    tag: T::Value,
    value: &W::Value,
    name: Name,
    choice: &'static str,
    at: usize,
    bytes: &[u8],
    output: &mut V,
) {
    let width = <T as Layout<'static>>::size(&<T as Layout<'static>>::EMPTY);
    let head = span_at(at, width);
    output.open(
        name,
        span_at(
            at,
            width.saturating_add(<W as Layout<'static>>::size(value)),
        ),
    );
    output.field(Name::Is("tag"), head, Value::Number(tag.into()));
    <W as Layout<'static>>::show(value, Name::Is(choice), head.end, bytes, output);
    output.close();
}

/// The bits of `number` that are `width` wide and have `below` bits under
/// them. `layout!` uses it.
#[doc(hidden)]
#[must_use]
pub const fn bits_of(number: u64, below: u32, width: u32) -> u64 {
    let field = if below < 64 { number >> below } else { 0 };
    field & most_in(width)
}

/// `field` with `below` bits under it. `layout!` uses it.
#[doc(hidden)]
#[must_use]
pub const fn bits_at(field: u64, below: u32) -> u64 {
    if below < 64 { field << below } else { 0 }
}

/// The largest number `width` bits hold. `layout!` uses it.
#[doc(hidden)]
#[must_use]
pub const fn most_in(width: u32) -> u64 {
    if width < 64 {
        (1u64 << width).wrapping_sub(1)
    } else {
        u64::MAX
    }
}

/// The wire type a `layout!` word names. `layout!` uses it; it is not
/// meant to be called.
#[doc(hidden)]
#[macro_export]
macro_rules! wire {
    (u8) => { u8 };
    ($int:ident be) => { $crate::layout::Int<$int, $crate::parse::Be> };
    ($int:ident le) => { $crate::layout::Int<$int, $crate::parse::Le> };
    (bytes($($length:tt)*)) => { $crate::layout::Prefixed<$crate::wire!($($length)*)> };
    (bytes) => { $crate::layout::ToEnd };
    ($wire:ty) => { $wire };
}

/// Declares a fixed layout.
///
/// From a struct whose fields carry wire types it writes the struct, its
/// parser and its emitter. From a struct over a number it writes the
/// bits of that number the same way, and from an enum over a tag a tagged
/// choice. The [module](mod@crate::layout) lists the wire types and shows each
/// form. A layout has at least one field or choice, and each ends with a
/// comma.
#[macro_export]
macro_rules! layout {
    // The forms, and the failure each has: `Flaw`, or the type after `else`.
    ($(#[$meta:meta])* $vis:vis struct $name:ident { $($body:tt)* }) => {
        $crate::layout!(@fields [[$(#[$meta])*] $vis $name [$crate::error::Flaw]] [] [] top
            $($body)*);
    };
    ($(#[$meta:meta])* $vis:vis struct $name:ident else $error:ty { $($body:tt)* }) => {
        $crate::layout!(@fields [[$(#[$meta])*] $vis $name [$error]] [] [] top $($body)*);
    };
    ($(#[$meta:meta])* $vis:vis struct $name:ident : u8 { $($body:tt)* }) => {
        $crate::layout!(@bits [[$(#[$meta])*] $vis $name [$crate::error::Flaw]] [u8] [u8]
            $($body)*);
    };
    ($(#[$meta:meta])* $vis:vis struct $name:ident : u8 else $error:ty { $($body:tt)* }) => {
        $crate::layout!(@bits [[$(#[$meta])*] $vis $name [$error]] [u8] [u8] $($body)*);
    };
    ($(#[$meta:meta])* $vis:vis struct $name:ident : $int:ident $order:ident { $($body:tt)* }) => {
        $crate::layout!(@bits [[$(#[$meta])*] $vis $name [$crate::error::Flaw]]
            [$int] [$crate::wire!($int $order)] $($body)*);
    };
    ($(#[$meta:meta])* $vis:vis struct $name:ident : $int:ident $order:ident else $error:ty
        { $($body:tt)* }) => {
        $crate::layout!(@bits [[$(#[$meta])*] $vis $name [$error]]
            [$int] [$crate::wire!($int $order)] $($body)*);
    };
    ($(#[$meta:meta])* $vis:vis enum $name:ident : u8 { $($body:tt)* }) => {
        $crate::layout!(@choice [[$(#[$meta])*] $vis $name [$crate::error::Flaw]] [u8]
            $($body)*);
    };
    ($(#[$meta:meta])* $vis:vis enum $name:ident : u8 else $error:ty { $($body:tt)* }) => {
        $crate::layout!(@choice [[$(#[$meta])*] $vis $name [$error]] [u8] $($body)*);
    };
    ($(#[$meta:meta])* $vis:vis enum $name:ident : $int:ident $order:ident { $($body:tt)* }) => {
        $crate::layout!(@choice [[$(#[$meta])*] $vis $name [$crate::error::Flaw]]
            [$crate::wire!($int $order)] $($body)*);
    };
    ($(#[$meta:meta])* $vis:vis enum $name:ident : $int:ident $order:ident else $error:ty
        { $($body:tt)* }) => {
        $crate::layout!(@choice [[$(#[$meta])*] $vis $name [$error]]
            [$crate::wire!($int $order)] $($body)*);
    };

    // One field at a time. First its wire type, from `layout!`'s words.
    (@fields $head:tt $all:tt $kept:tt top) => {
        $crate::layout!(@names $head $all $all $kept);
    };
    (@fields $head:tt $all:tt $kept:tt $cover:tt $(#[$m:meta])* $field:ident : u8 $($rest:tt)*) => {
        $crate::layout!(@more $head $all $kept $cover [$(#[$m])*] $field [u8] none $($rest)*);
    };
    (@fields $head:tt $all:tt $kept:tt $cover:tt
        $(#[$m:meta])* $field:ident : $int:ident be $($rest:tt)*) => {
        $crate::layout!(@more $head $all $kept $cover [$(#[$m])*] $field
            [$crate::wire!($int be)] none $($rest)*);
    };
    (@fields $head:tt $all:tt $kept:tt $cover:tt
        $(#[$m:meta])* $field:ident : $int:ident le $($rest:tt)*) => {
        $crate::layout!(@more $head $all $kept $cover [$(#[$m])*] $field
            [$crate::wire!($int le)] none $($rest)*);
    };
    (@fields $head:tt $all:tt $kept:tt $cover:tt
        $(#[$m:meta])* $field:ident : bytes ( $($length:tt)* ) $($rest:tt)*) => {
        $crate::layout!(@more $head $all $kept $cover [$(#[$m])*] $field
            [$crate::wire!(bytes($($length)*))] none $($rest)*);
    };
    (@fields $head:tt $all:tt $kept:tt $cover:tt
        $(#[$m:meta])* $field:ident : bytes $($rest:tt)*) => {
        $crate::layout!(@more $head $all $kept $cover [$(#[$m])*] $field
            [$crate::layout::ToEnd] none $($rest)*);
    };
    (@fields $head:tt $all:tt $kept:tt $cover:tt
        $(#[$m:meta])* $field:ident : list ( $int:ident be ; $count:ident ) $($rest:tt)*) => {
        $crate::layout!(@more $head $all $kept $cover [$(#[$m])*] $field
            [$crate::layout::ListOf<$crate::wire!($int be)>] [$count] $($rest)*);
    };
    (@fields $head:tt $all:tt $kept:tt $cover:tt
        $(#[$m:meta])* $field:ident : list ( $int:ident le ; $count:ident ) $($rest:tt)*) => {
        $crate::layout!(@more $head $all $kept $cover [$(#[$m])*] $field
            [$crate::layout::ListOf<$crate::wire!($int le)>] [$count] $($rest)*);
    };
    (@fields $head:tt $all:tt $kept:tt $cover:tt
        $(#[$m:meta])* $field:ident : list ( $item:ident ; $count:ident ) $($rest:tt)*) => {
        $crate::layout!(@more $head $all $kept $cover [$(#[$m])*] $field
            [$crate::layout::ListOf<$item>] [$count] $($rest)*);
    };
    (@fields $head:tt $all:tt $kept:tt $cover:tt
        $(#[$m:meta])* $field:ident : list ( $($item:tt)* ) $($rest:tt)*) => {
        $crate::layout!(@more $head $all $kept $cover [$(#[$m])*] $field
            [$crate::layout::ListOf<$crate::wire!($($item)*)>] none $($rest)*);
    };
    (@fields $head:tt $all:tt $kept:tt $cover:tt
        $(#[$m:meta])* $field:ident : $wire:ty $(where $rule:tt)* , $($rest:tt)*) => {
        $crate::layout!(@push $head $all $kept $cover [$(#[$m])*] $field [$wire] none
            [$($rule)*] [$($rest)*]);
    };

    // Then what follows the type: its rules, and the fields a length
    // covers.
    (@more $head:tt [$($all:tt)*] $kept:tt top $m:tt $field:ident $wire:tt $count:tt
        $(where $rule:tt)* covers { $($inside:tt)* } , $($rest:tt)*) => {
        $crate::layout!(@fields $head
            [$($all)* { $m $field $wire opens $count [$($rule)*] }] $kept
            [cover [$($rest)*]] $($inside)*);
    };
    (@more $head:tt $all:tt $kept:tt $cover:tt $m:tt $field:ident $wire:tt $count:tt
        $(where $rule:tt)* , $($rest:tt)*) => {
        $crate::layout!(@push $head $all $kept $cover $m $field $wire $count [$($rule)*]
            [$($rest)*]);
    };

    // The field's place: on its own, inside a length, or the last one a
    // length covers.
    (@push $head:tt [$($all:tt)*] [$($kept:tt)*] top $m:tt $field:ident $wire:tt $count:tt
        $rule:tt [$($rest:tt)*]) => {
        $crate::layout!(@fields $head [$($all)* { $m $field $wire plain $count $rule }]
            [$($kept)* { $m $field $wire }] top $($rest)*);
    };
    (@push $head:tt [$($all:tt)*] [$($kept:tt)*] [cover [$($after:tt)*]] $m:tt $field:ident
        $wire:tt $count:tt $rule:tt []) => {
        $crate::layout!(@fields $head [$($all)* { $m $field $wire closes $count $rule }]
            [$($kept)* { $m $field $wire }] top $($after)*);
    };
    (@push $head:tt [$($all:tt)*] [$($kept:tt)*] $cover:tt $m:tt $field:ident $wire:tt
        $count:tt $rule:tt [$($rest:tt)+]) => {
        $crate::layout!(@fields $head [$($all)* { $m $field $wire inside $count $rule }]
            [$($kept)* { $m $field $wire }] $cover $($rest)*);
    };

    (@names $head:tt $fields:tt $all:tt $kept:tt) => {
        $crate::layout!(@paths $head [] [] $all $kept);
    };

    // Each field's place among the nested pairs of values and parsers: a
    // `1` for each field before it.
    (@paths $head:tt [$($done:tt)*] [$($path:tt)*]
        [{ $m:tt $field:ident $($more:tt)* } $($rest:tt)*] $kept:tt) => {
        $crate::layout!(@paths $head [$($done)* { $m $field [$($path)*] $($more)* }]
            [$($path)* 1] [$($rest)*] $kept);
    };
    (@paths $head:tt [$({ $m:tt $field:ident $path:tt $($more:tt)* })+] $end:tt [] $kept:tt) => {
        $crate::layout!(@build $head [$({ $field $path })+]
            [$({ $m $field $path $($more)* })+] $kept);
    };

    // The parser or value of a field, by its place among the nested pairs.
    (@part $this:ident [$($one:tt)*]) => {
        ($this.parts.0 $(.$one)*).0
    };
    (@in $values:ident [$($one:tt)*]) => {
        ($values $(.$one)*).0
    };
    (@wires [$wire:ty] $([$rest:ty])*) => {
        ($wire, $crate::layout!(@wires $([$rest])*))
    };
    (@wires) => { () };
    (@parts_type [$wire:ty] $([$rest:ty])*) => {
        (<$wire as Layout<'static>>::Parser, $crate::layout!(@parts_type $([$rest])*))
    };
    (@parts_type) => { () };
    (@parts_value [$wire:ty] $([$rest:ty])*) => {
        (<$wire as Layout<'static>>::parser(), $crate::layout!(@parts_value $([$rest])*))
    };
    (@parts_value) => { () };

    // A struct's fields as nested pairs, each length empty.
    (@values $value:ident { opens $field:ident [$wire:ty] } $($rest:tt)*) => {
        (<$wire as Layout<'static>>::EMPTY, $crate::layout!(@values $value $($rest)*))
    };
    (@values $value:ident { $role:ident $field:ident [$wire:ty] } $($rest:tt)*) => {
        ($value.$field, $crate::layout!(@values $value $($rest)*))
    };
    (@values $value:ident) => { () };

    // Whether a field is a length, and whether a length covers it.
    (@opens opens) => { 1u64 };
    (@opens $other:ident) => { 0u64 };
    (@covers plain) => { 0u64 };
    (@covers opens) => { 0u64 };
    (@covers $covered:ident) => { 1u64 };

    // Every field has its type and its place: write the struct, and what
    // the record parser and the emitter need of it. The first list names
    // each field on the wire by its place, the second has every field on
    // the wire, and the third leaves out the lengths, which the struct
    // does not hold.
    (@build [[$(#[$meta:meta])*] $vis:vis $name:ident [$error:ty]] $names:tt
        [$({ [$(#[$m:meta])*] $field:ident $path:tt [$wire:ty] $role:tt $count:tt $rule:tt })+]
        [$({ [$(#[$km:meta])*] $keep:ident [$kwire:ty] })+]) => {
        $(#[$meta])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        $vis struct $name {
            $( $(#[$km])* pub $keep: <$kwire as $crate::layout::Layout<'static>>::Value, )+
        }

        #[allow(non_upper_case_globals, non_local_definitions)]
        impl $name { const CODEC: () = {
            use $crate::error::Flaw;
            use $crate::layout::Layout;

            // The place of each field, in order.
            #[allow(non_camel_case_types)]
            enum At { $($field,)+ }

            type FieldWires = $crate::layout!(@wires $([$wire])+);

            // Every field read so far, the lengths among them.
            #[derive(Clone, Copy)]
            #[allow(
                clippy::trailing_empty_array,
                reason = "one value per field, and a layout may end in an empty array; \
                          it is no C flexible array"
            )]
            pub struct Seen { $($field: <$wire as Layout<'static>>::Value,)+ }

            // The fields' parsers, as nested pairs.
            pub struct Parts($crate::layout!(@parts_type $([$wire])+));

            impl $crate::layout::Parts for Parts {
                fn full_at(&self, at: usize) -> bool {
                    self.0.full_at(at)
                }

                fn byte_at(&mut self, at: usize, byte: u8) {
                    self.0.byte_at(at, byte)
                }

                fn run_at(&mut self, at: usize, bytes: &[u8], used: usize, limit: usize) -> usize {
                    self.0.run_at(at, bytes, used, limit)
                }

                fn reset(&mut self) {
                    self.0.reset()
                }
            }

            impl $crate::layout::Fields for $name {
                type Error = $error;
                type Seen = Seen;
                type Parts = Parts;
                const DONE: usize = [$(At::$field as usize,)+].len();
                const COVERED: u64 = 0u64
                    $(| ($crate::layout!(@covers $role) << (At::$field as u32)))+;
                const NOTHING: Seen = Seen { $($field: <$wire as Layout<'static>>::EMPTY,)+ };

                fn parts() -> Parts {
                    Parts($crate::layout!(@parts_value $([$wire])+))
                }

                #[allow(unused_variables)]
                fn settle_field(this: &mut $crate::layout::Record<$name>, ending: bool) -> Result<bool, $error> {
                    $(
                        if this.at == At::$field as usize {
                            $crate::layout!(@count $count this $path);
                            let boundary = $crate::layout!(@boundary $role this);
                            let untouched = (this.used == 0) & (this.at == 0);
                            let found = match $crate::layout::field::<$wire, $error>(
                                &mut $crate::layout!(@part this $path), ending, boundary, untouched, this.base,
                            ) {
                                Ok(Some(found)) => found,
                                Ok(None) => return Ok(false),
                                Err(error) => return Err(error),
                            };
                            $crate::layout!(@settle this $names $field $path [$wire] $role $rule found);
                            return Ok(true);
                        }
                    )+
                    Ok(false)
                }

                fn value(seen: &Seen) -> $name {
                    $name { $($keep: seen.$keep,)+ }
                }
            }

            impl $crate::layout::Writes for $name {
                type Wires = FieldWires;
                const OPENS: u64 = 0u64
                    $(| ($crate::layout!(@opens $role) << (At::$field as u32)))+;
                const NAME: &'static str = stringify!($name);
                const NAMES: &'static [&'static str] = &[$(stringify!($field),)+];

                #[allow(unused_variables)]
                fn from_values(values: &$crate::layout::Values<$name>) -> $name {
                    $crate::layout!(@bind values $names);
                    $name { $($keep,)+ }
                }

                fn values(value: &$name) -> $crate::layout::Values<$name> {
                    $crate::layout!(@values value $({ $role $field [$wire] })+)
                }
            }

            impl<'a> Layout<'a> for $name {
                type Value = $name;
                type Error = $error;
                type Parser = $crate::layout::Record<$name>;
                type Emitter = <FieldWires as $crate::layout::Emits<'a, $error>>::Emitter;
                const EMPTY: $name = $name { $($keep: <$kwire as Layout<'static>>::EMPTY,)+ };

                fn parser() -> $crate::layout::Record<$name> {
                    $crate::layout::Record::new()
                }

                /// Each length is the size of the fields it covers.
                #[allow(unused_variables, unused_mut)]
                fn emitter(value: &$name, bytes: &'a [u8]) -> Result<Self::Emitter, $error> {
                    let mut values = <$name as $crate::layout::Writes>::values(value);
                    $( $crate::layout!(@length $role values $field $path $name); )+
                    $crate::layout!(@bind values $names);
                    $( $crate::layout!(@agree $count $field); )+
                    $( $crate::layout!(@check $rule $field); )+
                    <FieldWires as $crate::layout::Emits<'a, $error>>::emitter(&values, bytes)
                }

                fn size(value: &$name) -> usize {
                    $crate::layout::record_size(value)
                }

                fn shifted(value: $name, by: usize) -> Result<$name, Flaw> {
                    $crate::layout::record_shifted(&value, by)
                }

                fn show<V: $crate::view::View>(value: &$name, name: $crate::view::Name, at: usize, bytes: &[u8], output: &mut V) {
                    $crate::layout::record_show(value, name, at, bytes, output);
                }

                /// Every field read straight from the slice, one after
                /// another, then every rule checked. A struct with a length
                /// reads through its parser.
                #[allow(unused_variables, clippy::question_mark)]
                #[inline]
                fn read(bytes: &[u8]) -> Option<($name, usize)> {
                    if <$name as $crate::layout::Writes>::OPENS != 0 {
                        return None;
                    }
                    if bytes.len() < <$name as Layout<'static>>::size(&<$name as Layout<'static>>::EMPTY) {
                        return None;
                    }
                    let Some((values, end)) = <FieldWires as $crate::layout::Wires>::read(bytes, 0) else {
                        return None;
                    };
                    $crate::layout!(@bind values $names);
                    $( $crate::layout!(@read_check $rule $field); )+
                    Some((<$name as $crate::layout::Writes>::from_values(&values), end))
                }
            }
        }; }
    };

    // A choice's value read straight from the bytes after its tag, its
    // spans counted from the tag.
    (@read_arm [$wire:ty] $rest:ident $width:ident) => {
        match <$wire as Layout<'static>>::read($rest) {
            Some((found, size)) => match <$wire as Layout<'static>>::shifted(found, $width) {
                Ok(found) => (found, size),
                Err(_) => return None,
            },
            None => return None,
        }
    };
    (@read_sum ($value:expr) $width:ident $size:ident) => {
        match $width.checked_add($size) {
            Some(size) => Some(($value, size)),
            None => None,
        }
    };
    (@read_check [$($rule:tt)*] $field:ident) => {
        $( $crate::layout!(@read_rule $rule $field); )*
    };
    (@read_rule ($allowed:pat, else $refusal:expr) $field:ident) => {
        if !matches!($field, $allowed) {
            return None;
        }
    };
    (@read_rule { $holds:expr, else $refusal:expr } $field:ident) => {
        if !($holds) {
            return None;
        }
    };

    // A counted list is told its count, from the field that holds it.
    (@count none $this:ident $path:tt) => {};
    (@count [$count:ident] $this:ident $path:tt) => {
        $crate::layout!(@part $this $path).set_count(
            match $crate::parse::count_of($crate::parse::Number::wide($this.seen.$count)) {
                Some(count) => count,
                None => return Err(Flaw::Long.into()),
            },
        );
    };

    (@boundary plain $this:ident) => { false };
    (@boundary opens $this:ident) => { false };
    (@boundary $covered:ident $this:ident) => { $this.left == 0 };

    // A field has arrived, its spans placed in the message: check its rule,
    // and move to the next field.
    (@settle $this:ident $names:tt $field:ident $path:tt [$wire:ty] $role:tt $rule:tt
        $found:ident) => {
        $this.seen.$field = $found;
        $crate::layout!(@ruled $this $names $rule $field);
        $crate::layout!(@role $role $this $field);
        $this.base = $this.used;
        $this.at = $this.at.saturating_add(1);
    };

    // A field with no rule binds nothing.
    (@ruled $this:ident $names:tt [] $field:ident) => {};
    (@ruled $this:ident $names:tt $rule:tt $field:ident) => {
        {
            $crate::layout!(@read $this $names);
            $crate::layout!(@check $rule $field);
        }
    };

    (@read $this:ident [$({ $field:ident $path:tt })+]) => {
        $( let $field = $this.seen.$field; )+
    };
    (@bind $values:ident [$({ $field:ident [$($one:tt)*] })+]) => {
        $( let $field = $crate::layout!(@in $values [$($one)*]); )+
    };

    // Each rule of a field in turn: a pattern its value matches, or a
    // condition that holds.
    (@check [$($rule:tt)*] $field:ident) => {
        $( $crate::layout!(@rule $rule $field); )*
    };
    (@rule ($allowed:pat, else $refusal:expr) $field:ident) => {
        if !matches!($field, $allowed) {
            return Err($refusal);
        }
    };
    (@rule { $holds:expr, else $refusal:expr } $field:ident) => {
        if !($holds) {
            return Err($refusal);
        }
    };

    (@role plain $this:ident $field:ident) => {};
    (@role inside $this:ident $field:ident) => {};
    (@role opens $this:ident $field:ident) => {
        $this.left = match $crate::parse::count_of($crate::parse::Number::wide($this.seen.$field)) {
            Some(left) => left,
            None => return Err(Flaw::Long.into()),
        };
    };
    (@role closes $this:ident $field:ident) => {
        if $this.left != 0 {
            return Err(Flaw::Spare.into());
        }
    };

    // Writing: each length is the size of the fields it covers.
    (@length opens $values:ident $field:ident $path:tt $name:ident) => {
        $crate::layout!(@in $values $path) = match $crate::parse::narrow(<<$name as $crate::layout::Writes>::Wires as $crate::layout::Wires>::length(
            &$values, At::$field as usize, <$name as $crate::layout::Fields>::COVERED,
        ) as u64) {
            Some(length) => length,
            None => return Err(Flaw::Size.into()),
        };
    };
    (@length $other:ident $values:ident $field:ident $path:tt $name:ident) => {};

    (@agree none $field:ident) => {};
    (@agree [$count:ident] $field:ident) => {
        let agreed = match $crate::parse::count_of($crate::parse::Number::wide($count)) {
            Some(count) => count == $field.count,
            None => false,
        };
        if !agreed {
            return Err(Flaw::Size.into());
        }
    };

    // The bits of one number, most significant first.
    (@bits [[$(#[$meta:meta])*] $vis:vis $name:ident [$error:ty]] [$int:ident] [$wire:ty]
        $( $(#[$m:meta])* $field:ident : $width:literal $(where $rule:tt)* , )+) => {
        $(#[$meta])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        $vis struct $name {
            $( $(#[$m])* pub $field: $int, )+
        }

        #[allow(non_upper_case_globals, non_local_definitions)]
        impl $name { const CODEC: () = {
            use $crate::error::Flaw;
            use $crate::layout::Layout;
            use $crate::parse::{Bytewise, Fed, Parse};
            use $crate::layout::{SM, Source};

            const BITS: u32 = <$int>::BITS;
            const _: () = {
                let mut sum = 0u32;
                $(
                    assert!($width >= 1, "a field has at least one bit");
                    sum = sum.saturating_add($width);
                )+
                assert!(sum == BITS, "the fields take every bit of the number");
            };

            pub struct Parser {
                number: <$wire as Layout<'static>>::Parser,
                out: Option<Result<Fed<$name>, $error>>,
                given: bool,
            }
            impl Parser {
                #[allow(unused_variables, unused_assignments)]
                fn split(number: $int) -> Result<$name, $error> {
                    let number = u64::from(number);
                    let mut below = BITS;
                    $(
                        below = below.saturating_sub($width);
                        let $field = $crate::layout::bits_of(number, below, $width) as $int;
                    )+
                    $( $crate::layout!(@check [$($rule)*] $field); )+
                    Ok($name { $($field,)+ })
                }
                fn advance_byte(&mut self, byte: u8) {
                    self.number.byte(byte);
                    if let Some(out) = self.number.next() {
                        self.given = true;
                        self.out = Some(match out {
                            Ok(Fed::Last(number)) => match Self::split(number) {
                                Ok(found) => Ok(Fed::Last(found)),
                                Err(error) => Err(error),
                            },
                            Ok(Fed::More(_)) => Err(Flaw::Size.into()),
                            Err(failure) => Err(<$error>::from(Into::<Flaw>::into(failure))),
                        });
                    }
                }
            }
            impl $crate::parse::Bytewise for Parser {
                fn full(&self) -> bool { self.given }

                fn byte(&mut self, byte: u8) {
                    if self.full() { return; }
                    self.advance_byte(byte);
                }
            }

            impl $crate::layout::SM<u8> for Parser {
                fn step<I: $crate::layout::Source<u8>>(
                    &mut self, now: $crate::layout::Time, inputs: &mut I,
                ) -> Option<$crate::layout::Time> {
                    $crate::parse::pull(self, now, inputs)
                }
            }
            impl $crate::layout::Source<Result<Fed<$name>, $error>> for Parser {
                fn next(&mut self) -> Option<Result<Fed<$name>, $error>> { self.out.take() }
            }
            impl Parse for Parser {
                type Out = $name;
                type Error = $error;
                fn end(&mut self) -> Result<(), $error> {
                    match self.number.end() {
                        Ok(()) => Ok(()),
                        Err(failure) => Err(<$error>::from(Into::<Flaw>::into(failure))),
                    }
                }
                fn reset(&mut self) { self.number.reset(); self.out = None; self.given = false; }
                fn show<V: $crate::view::View>(&self, found: &$name, place: $crate::view::Place<'_>, output: &mut V) {
                    show_fields(found, $crate::view::Name::Is(stringify!($name)), place.fed, $crate::parse::rest(place.input, place.fed), output);
                }
            }

            impl<'a> Layout<'a> for $name {
                type Value = $name;
                type Error = $error;
                type Parser = Parser;
                type Emitter = <$wire as Layout<'a>>::Emitter;
                const EMPTY: $name = $name { $($field: 0,)+ };

                fn parser() -> Parser {
                    Parser { number: <$wire as Layout<'static>>::parser(), out: None, given: false }
                }

                #[allow(unused_variables, unused_assignments)]
                fn emitter(
                    value: &$name,
                    bytes: &'a [u8],
                ) -> Result<Self::Emitter, $error> {
                    let mut number = 0u64;
                    let mut below = BITS;
                    $(
                        let $field = value.$field;
                        if u64::from($field) > $crate::layout::most_in($width) {
                            return Err(<$error>::from(Flaw::Size));
                        }
                        below = below.saturating_sub($width);
                        number |= $crate::layout::bits_at(u64::from($field), below);
                    )+
                    $( $crate::layout!(@check [$($rule)*] $field); )+
                    match <$wire as Layout<'a>>::emitter(&(number as $int), bytes) {
                        Ok(emitter) => Ok(emitter),
                        Err(failure) => Err(<$error>::from(failure)),
                    }
                }

                fn size(value: &$name) -> usize { wire_size(value) }

                fn shifted(value: $name, _: usize) -> Result<$name, Flaw> {
                    Ok(value)
                }

                /// The number read straight from the slice, then split.
                #[inline]
                fn read(bytes: &[u8]) -> Option<($name, usize)> {
                    let (number, size) = match <$wire as Layout<'a>>::read(bytes) {
                        Some(found) => found,
                        None => return None,
                    };
                    match Parser::split(number) {
                        Ok(found) => Some((found, size)),
                        Err(_) => None,
                    }
                }

                /// A group over the number's bytes, with each field
                /// inside it as bits of the number.
                #[allow(unused_assignments)]
                fn show<V: $crate::view::View>(value: &$name, name: $crate::view::Name, at: usize, bytes: &[u8], output: &mut V) {
                    show_fields(value, name, at, bytes, output);
                }
            }

            fn wire_size(_value: &$name) -> usize {
                    (BITS / 8) as usize
                }

            fn show_fields<V: $crate::view::View>(
                    value: &$name,
                    name: $crate::view::Name,
                    at: usize,
                    _: &[u8],
                    output: &mut V,
                ) {
                    let span = $crate::layout::span_at(at, (BITS / 8) as usize);
                    output.open(name, span);
                    let mut below = BITS;
                    $(
                        below = below.saturating_sub($width);
                        output.field(
                            $crate::view::Name::Is(stringify!($field)),
                            span,
                            $crate::view::Value::Bits {
                                value: u64::from(value.$field),
                                below,
                                width: $width,
                            },
                        );
                    )+
                    output.close();
                }


        }; }
    };

    // A tagged choice: the tag, then the layout the tag names.
    (@choice [[$(#[$meta:meta])*] $vis:vis $name:ident [$error:ty]] [$tag:ty]
        $( $(#[$m:meta])* $choice:ident($($wire:tt)+) = $value:literal, )+
        $( _ & $bit:literal => $flagged:ident($($fwire:tt)+), )?
        $( _ => $other:ident($($owire:tt)+), )?) => {
        $crate::layout!(@chosen [[$(#[$meta])*] $vis $name [$error]] [$tag]
            [$({ [$(#[$m])*] $choice [$crate::wire!($($wire)+)] $value })+]
            [$($bit $flagged [$crate::wire!($($fwire)+)])?]
            [$($other [$crate::wire!($($owire)+)])?]);
    };
    (@chosen [[$(#[$meta:meta])*] $vis:vis $name:ident [$error:ty]] [$tag:ty]
        [$({ [$(#[$m:meta])*] $choice:ident [$wire:ty] $value:literal })+]
        [$($bit:literal $flagged:ident [$fwire:ty])?]
        [$($other:ident [$owire:ty])?]) => {
        $(#[$meta])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        $vis enum $name {
            $( $(#[$m])* $choice(<$wire as $crate::layout::Layout<'static>>::Value), )+
            $(
                /// A tag with the flag bit set: the tag without the bit,
                /// then what follows it.
                $flagged(
                    <$tag as $crate::layout::Layout<'static>>::Value,
                    <$fwire as $crate::layout::Layout<'static>>::Value,
                ),
            )?
            $(
                /// Any other tag, then what follows it.
                $other(
                    <$tag as $crate::layout::Layout<'static>>::Value,
                    <$owire as $crate::layout::Layout<'static>>::Value,
                ),
            )?
        }

        #[allow(non_upper_case_globals, non_local_definitions)]
        impl $name { const CODEC: () = {
            use $crate::emit::Emit;
            use $crate::error::Flaw;
            use $crate::layout::Layout;
            use $crate::parse::{Bytewise, Fed, Parse};
            use $crate::layout::{SM, Source};

            type Tag = <$tag as Layout<'static>>::Value;

            // The tag, then the place of each choice, in order.
            #[derive(Clone, Copy, PartialEq, Eq)]
            enum At { Tag, $($choice,)+ $($flagged,)? $($other,)? }


            #[allow(non_snake_case)]
            struct Parts {
                $($choice: <$wire as Layout<'static>>::Parser,)+
                $($flagged: <$fwire as Layout<'static>>::Parser,)?
                $($other: <$owire as Layout<'static>>::Parser,)?
            }

            pub struct Parser {
                at: Option<At>,
                base: usize,
                tag: Tag,
                head: <$tag as Layout<'static>>::Parser,
                parts: Parts,
                out: Option<Result<Fed<$name>, $error>>,
            }
            impl Parser {
                // The place a tag names.
                #[allow(unreachable_code)]
                fn place(&mut self, tag: Tag) -> Result<At, $error> {
                    self.tag = tag;
                    $(
                        if tag & $bit != 0 {
                            self.tag = tag & !$bit;
                            return Ok(At::$flagged);
                        }
                    )?
                    Ok(match tag {
                        $( $value => At::$choice, )+
                        _ => {
                            $( return Ok(At::$other); )?
                            return Err(<$error>::from(Flaw::Tag));
                        }
                    })
                }
                // The choice has arrived: give it.
                fn give(&mut self, found: Option<$name>) {
                    if let Some(found) = found {
                        self.out = Some(Ok(Fed::Last(found)));
                        self.at = None;
                    }
                }

                fn settle_tag(&mut self, ending: bool) -> Result<(), $error> {
                    if matches!(self.at, Some(At::Tag)) {
                        match $crate::layout::take::<$tag>(&mut self.head, ending, false, true) {
                            Ok(Some(tag)) => self.at = Some(self.place(tag)?),
                            Ok(None) => {}
                            Err($crate::layout::Stop::Flaw(flaw)) => return Err(<$error>::from(flaw)),
                            Err($crate::layout::Stop::Part(failure)) => return Err(<$error>::from(failure)),
                        }
                    }
                    Ok(())
                }

                fn settle(&mut self, ending: bool) -> Result<(), $error> {
                    if self.at.is_none() { return Ok(()); }
                    self.settle_tag(ending)?;
                    let base = self.base;
                    let tag = self.tag;
                    let found = match self.at {
                        $( Some(At::$choice) => {
                            match $crate::layout::field::<$wire, $error>(&mut self.parts.$choice, ending, false, false, base) {
                                Ok(Some(found)) => Some($name::$choice(found)),
                                Ok(None) => None,
                                Err(error) => return Err(error),
                            }
                        } )+
                        $( Some(At::$flagged) => {
                            match $crate::layout::field::<$fwire, $error>(&mut self.parts.$flagged, ending, false, false, base) {
                                Ok(Some(found)) => Some($name::$flagged(tag, found)),
                                Ok(None) => None,
                                Err(error) => return Err(error),
                            }
                        } )?
                        $( Some(At::$other) => {
                            match $crate::layout::field::<$owire, $error>(&mut self.parts.$other, ending, false, false, base) {
                                Ok(Some(found)) => Some($name::$other(tag, found)),
                                Ok(None) => None,
                                Err(error) => return Err(error),
                            }
                        } )?
                        _ => None,
                    };
                    self.give(found);
                    Ok(())
                }
                fn advance_byte(&mut self, byte: u8) -> Result<(), $error> {
                    if matches!(self.at, Some(At::Tag)) {
                        self.head.byte(byte);
                        self.base = self.base.checked_add(1).ok_or(Flaw::Long)?;
                    } else {

                    match self.at {
                        $( Some(At::$choice) => self.parts.$choice.byte(byte), )+
                        $( Some(At::$flagged) => self.parts.$flagged.byte(byte), )?
                        $( Some(At::$other) => self.parts.$other.byte(byte), )?
                        _ => {}
                    }

                    }
                    self.settle(false)
                }
            }
            impl $crate::parse::Bytewise for Parser {
                fn full(&self) -> bool {
                    if self.out.is_some() { return true; }
                    match self.at {
                        None => true,
                        Some(At::Tag) => self.head.full(),
                        $( Some(At::$choice) => self.parts.$choice.full(), )+
                        $( Some(At::$flagged) => self.parts.$flagged.full(), )?
                        $( Some(At::$other) => self.parts.$other.full(), )?
                    }
                }

                fn byte(&mut self, byte: u8) {
                    if self.full() { return; }
                    if let Err(error) = self.advance_byte(byte) {
                        self.at = None;
                        self.out = Some(Err(error));
                    }
                }

                fn run(&mut self, bytes: &[u8]) -> usize {
                    if self.full() { return 0; }
                    let count = match self.at {
                        $( Some(At::$choice) => self.parts.$choice.run(bytes), )+
                        $( Some(At::$flagged) => self.parts.$flagged.run(bytes), )?
                        $( Some(At::$other) => self.parts.$other.run(bytes), )?
                        _ => 0,
                    };
                    if count != 0 {
                        if let Err(error) = self.settle(false) {
                            self.at = None;
                            self.out = Some(Err(error));
                        }
                    }
                    count
                }
            }

            impl $crate::layout::SM<u8> for Parser {
                fn step<I: $crate::layout::Source<u8>>(
                    &mut self, now: $crate::layout::Time, inputs: &mut I,
                ) -> Option<$crate::layout::Time> {
                    $crate::parse::pull(self, now, inputs)
                }
            }
            impl $crate::layout::Source<Result<Fed<$name>, $error>> for Parser {
                fn next(&mut self) -> Option<Result<Fed<$name>, $error>> {
                    if self.out.is_none() {
                        if let Err(error) = self.settle(false) {
                            self.at = None;
                            self.out = Some(Err(error));
                        }
                    }
                    self.out.take()
                }
            }
            impl Parse for Parser {
                type Out = $name;
                type Error = $error;
                fn end(&mut self) -> Result<(), $error> { self.settle(true) }
                fn reset(&mut self) {
                    self.at = Some(At::Tag); self.base = 0; self.out = None;
                    self.head.reset();
                    $( self.parts.$choice.reset(); )+
                    $( self.parts.$flagged.reset(); )?
                    $( self.parts.$other.reset(); )?
                }
                fn show<V: $crate::view::View>(&self, found: &$name, place: $crate::view::Place<'_>, output: &mut V) {
                    show_fields(found, $crate::view::Name::Is(stringify!($name)), place.fed, $crate::parse::rest(place.input, place.fed), output);
                }
            }

            pub enum Emitter<'a> {
                $( $choice($crate::parse::Seq<<$tag as Layout<'a>>::Emitter, <$wire as Layout<'a>>::Emitter>), )+
                $( $flagged($crate::parse::Seq<<$tag as Layout<'a>>::Emitter, <$fwire as Layout<'a>>::Emitter>), )?
                $( $other($crate::parse::Seq<<$tag as Layout<'a>>::Emitter, <$owire as Layout<'a>>::Emitter>), )?
            }

            impl Emit for Emitter<'_> {
                #[inline]
                fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
                    match self {
                        $( Self::$choice(emitter) => emitter.emit(out), )+
                        $( Self::$flagged(emitter) => emitter.emit(out), )?
                        $( Self::$other(emitter) => emitter.emit(out), )?
                    }
                }
            }

            impl<'a> Layout<'a> for $name {
                type Value = $name;
                type Error = $error;
                type Parser = Parser;
                type Emitter = Emitter<'a>;
                const EMPTY: $name = $crate::layout!(@empty $name $($choice [$wire])+);

                fn parser() -> Parser {
                    Parser {
                        at: Some(At::Tag),
                        base: 0,
                        tag: <$tag as Layout<'static>>::EMPTY,
                        out: None,
                        head: <$tag as Layout<'static>>::parser(),
                        parts: Parts {
                            $($choice: <$wire as Layout<'static>>::parser(),)+
                            $($flagged: <$fwire as Layout<'static>>::parser(),)?
                            $($other: <$owire as Layout<'static>>::parser(),)?
                        },
                    }
                }

                /// A tag is refused where its parser would read it as
                /// another choice: a flagged or other tag that names a
                /// choice, or that has the flag bit set.
                fn emitter(value: &$name, bytes: &'a [u8]) -> Result<Emitter<'a>, $error> {
                    match value {
                        $( $name::$choice(value) => {
                            match $crate::layout::tagged::<$tag, $wire, $error>(&$value, value, bytes) {
                                Ok(emitter) => Ok(Emitter::$choice(emitter)),
                                Err(error) => Err(error),
                            }
                        }, )+
                        $( $name::$flagged(tag, value) => {
                            if *tag & $bit != 0 {
                                return Err(<$error>::from(Flaw::Tag));
                            }
                            match $crate::layout::tagged::<$tag, $fwire, $error>(&(*tag | $bit), value, bytes) {
                                Ok(emitter) => Ok(Emitter::$flagged(emitter)),
                                Err(error) => Err(error),
                            }
                        } )?
                        $( $name::$other(tag, value) => {
                            if *tag & FLAG != 0 {
                                return Err(<$error>::from(Flaw::Tag));
                            }
                            if named(*tag) {
                                return Err(<$error>::from(Flaw::Tag));
                            }
                            match $crate::layout::tagged::<$tag, $owire, $error>(tag, value, bytes) {
                                Ok(emitter) => Ok(Emitter::$other(emitter)),
                                Err(error) => Err(error),
                            }
                        } )?
                    }
                }

                /// The tag read straight from the slice, then the choice it
                /// names on the bytes after it.
                #[allow(unreachable_code, unused_variables)]
                #[inline]
                fn read(bytes: &[u8]) -> Option<($name, usize)> {
                    let (tag, width) = match <$tag as Layout<'static>>::read(bytes) {
                        Some(found) => found,
                        None => return None,
                    };
                    let rest = $crate::parse::rest(bytes, width);
                    $(
                        if tag & $bit != 0 {
                            let (found, size) = $crate::layout!(@read_arm [$fwire] rest width);
                            return $crate::layout!(@read_sum ($name::$flagged(tag & !$bit, found)) width size);
                        }
                    )?
                    match tag {
                        $( $value => {
                            let (found, size) = $crate::layout!(@read_arm [$wire] rest width);
                            $crate::layout!(@read_sum ($name::$choice(found)) width size)
                        } )+
                        _ => {
                            $(
                                let (found, size) = $crate::layout!(@read_arm [$owire] rest width);
                                return $crate::layout!(@read_sum ($name::$other(tag, found)) width size);
                            )?
                            None
                        }
                    }
                }

                fn size(value: &$name) -> usize {
                    let choice = match value {
                        $( $name::$choice(value) => <$wire as Layout<'static>>::size(value), )+
                        $( $name::$flagged(_, value) => <$fwire as Layout<'static>>::size(value), )?
                        $( $name::$other(_, value) => <$owire as Layout<'static>>::size(value), )?
                    };
                    <$tag as Layout<'static>>::size(&<$tag as Layout<'static>>::EMPTY).saturating_add(choice)
                }

                fn shifted(value: $name, by: usize) -> Result<$name, Flaw> {
                    match value {
                        $( $name::$choice(value) => match <$wire as Layout<'static>>::shifted(value, by) {
                            Ok(value) => Ok($name::$choice(value)),
                            Err(flaw) => Err(flaw),
                        }, )+
                        $( $name::$flagged(tag, value) => match <$fwire as Layout<'static>>::shifted(value, by) {
                            Ok(value) => Ok($name::$flagged(tag, value)),
                            Err(flaw) => Err(flaw),
                        }, )?
                        $( $name::$other(tag, value) => match <$owire as Layout<'static>>::shifted(value, by) {
                            Ok(value) => Ok($name::$other(tag, value)),
                            Err(flaw) => Err(flaw),
                        }, )?
                    }
                }

                fn show<V: $crate::view::View>(value: &$name, name: $crate::view::Name, at: usize, bytes: &[u8], output: &mut V) {
                    show_fields(value, name, at, bytes, output);
                }
            }

            // The flag bit, if tags have one.
            #[allow(dead_code)]
            const FLAG: Tag = 0 $( | $bit )?;

            // Whether a tag names a choice.
            #[allow(dead_code)]
            fn named(tag: Tag) -> bool {
                matches!(tag, $($value)|+)
            }

            /// A group of two: the tag as it is on the wire, then the
            /// choice, under the choice's name.
            fn show_fields<V: $crate::view::View>(
                value: &$name,
                name: $crate::view::Name,
                at: usize,
                bytes: &[u8],
                output: &mut V,
            ) {
                match value {
                    $( $name::$choice(value) => {
                        $crate::layout::choice_show::<$tag, $wire, V>(
                            $value, value, name, stringify!($choice), at, bytes, output,
                        )
                    } )+
                    $( $name::$flagged(tag, value) => {
                        $crate::layout::choice_show::<$tag, $fwire, V>(
                            *tag | $bit, value, name, stringify!($flagged), at, bytes, output,
                        )
                    } )?
                    $( $name::$other(tag, value) => {
                        $crate::layout::choice_show::<$tag, $owire, V>(
                            *tag, value, name, stringify!($other), at, bytes, output,
                        )
                    } )?
                }
            }
        }; }
    };

    (@empty $name:ident $first:ident [$wire:ty] $($rest:tt)*) => {
        $name::$first(<$wire as $crate::layout::Layout<'static>>::EMPTY)
    };
}
