//! Fixed layouts, declared.
//!
//! [`layout!`](crate::layout!) takes a struct whose fields carry wire
//! types. It writes the struct, a parser for it and an emitter for it, each
//! a state machine.
//!
//! ```
//! use fictionet_codec::layout;
//! use fictionet_codec::layout::Layout;
//! use fictionet_codec::parse::{Fed, Parse};
//! use fictionet_codec::emit::Emit;
//!
//! layout! {
//!     /// A record with a name.
//!     pub struct Record {
//!         kind: u8,
//!         flags: u16 be,
//!         serial: u32 le,
//!         station: [u8; 6],
//!         name: bytes(u8),
//!     }
//! }
//!
//! let wire = [7, 0x80, 0x01, 4, 3, 2, 1, 1, 2, 3, 4, 5, 6, 2, b'h', b'i'];
//! let mut parser = Record::parser();
//! // Cut anywhere: the first call uses its bytes and finds nothing yet.
//! assert!(matches!(parser.feed(&wire[..9]), Ok((9, Fed::Nothing))));
//! let Ok((7, Fed::Last(record))) = parser.feed(&wire[9..]) else {
//!     panic!("the record ends with its name");
//! };
//! assert_eq!((record.kind, record.flags, record.serial), (7, 0x8001, 0x0102_0304));
//! // A payload field is a span of the message, counted from its first byte.
//! assert_eq!(record.name.of(&wire), Some(&b"hi"[..]));
//!
//! let mut out = [0; 16];
//! let (written, done) = Record::emitter(&record, &wire)?.emit(&mut out);
//! assert!(done);
//! assert_eq!(&out[..written], &wire);
//! # Ok::<(), fictionet_codec::Flaw>(())
//! ```
//!
//! # Wire types
//!
//! | In `layout!` | On the wire | In the struct |
//! |---|---|---|
//! | `u8` | one byte | `u8` |
//! | `u16 be`, `u16 le`, and so for `u32`, `u64` | a number in that byte order | `u16`, `u32`, `u64` |
//! | `[u8; N]` | `N` bytes | `[u8; N]` |
//! | `bytes(u8)`, `bytes(u16 be)`, and so on | a length, then that many bytes | [`Span`] |
//! | `bytes` | every byte to the end | [`Span`] |
//! | `list(T; count)` | as many `T` as the earlier field `count` says | [`List<T>`] |
//! | `list(T)` | one `T` after another to the end | [`List<T>`] |
//! | the name of another layout | that layout | its struct or enum |
//!
//! "The end" is the end of the length that covers the field, or else the
//! end of the input: a value that runs to the end of the input comes out
//! of [`Parse::end`].
//!
//! # Lengths, rules and errors
//!
//! A length that covers the fields after it is written with `covers`. The
//! struct does not hold it: the parser checks it and the emitter works it
//! out. A rule on a value is written with `where`, as a pattern in
//! parentheses or a condition in braces over the fields read so far, and
//! names the error for a value that breaks it. A field may have several. A condition must hold or
//! fail for any values, never panic. The rule is checked as the
//! field arrives, so a frame with a bad length is refused at the length.
//! The emitter checks the same rules, so it writes nothing its parser
//! would refuse.
//!
//! ```
//! # use fictionet_codec::{Flaw, layout};
//! # use fictionet_codec::layout::Layout;
//! # use fictionet_codec::parse::Parse;
//! #[derive(Debug, PartialEq)]
//! pub enum Error {
//!     Quantity,
//!     Count,
//!     Shape(Flaw),
//! }
//! impl From<Flaw> for Error {
//!     fn from(flaw: Flaw) -> Error {
//!         Error::Shape(flaw)
//!     }
//! }
//!
//! layout! {
//!     /// Sets registers: how many, how many bytes they take, their values.
//!     pub struct Write else Error {
//!         quantity: u16 be where (1..=123, else Error::Quantity),
//!         count: u8 where { u32::from(count) == u32::from(quantity) * 2, else Error::Count } covers {
//!             values: list(u16 be; quantity),
//!         },
//!     }
//! }
//!
//! // The count is wrong, and is refused before any value is read.
//! assert_eq!(Write::parser().feed(&[0, 2, 5]).err(), Some(Error::Count));
//! ```
//!
//! A layout without `else` has the error [`Flaw`]. An error type named
//! with `else` is made from a [`Flaw`], and from the error of any layout
//! nested in it.
//!
//! # Bits and tags
//!
//! The bits of one number are a struct over that number, most significant
//! bits first. A tagged choice is an enum over its tag. After its choices
//! it may have an arm for tags that carry a flag bit and an arm for every
//! other tag, each of which holds the tag beside what follows it:
//!
//! ```
//! # use fictionet_codec::layout;
//! layout! {
//!     pub struct Control: u8 {
//!         urgent: 1,
//!         reserved: 3,
//!         kind: 4,
//!     }
//! }
//! layout! {
//!     pub struct Ping {
//!         token: u32 be,
//!     }
//! }
//! layout! {
//!     /// What a peer sends.
//!     pub enum Message: u8 {
//!         Ping(Ping) = 1,
//!         Control(Control) = 2,
//!         _ & 0x80 => Failed(u8),
//!         _ => Other(bytes),
//!     }
//! }
//! ```
//!
//! # Payload
//!
//! The struct borrows nothing. A payload field is a [`Span`] counted from
//! the first byte of the outermost message, the same however the input was
//! cut. The parser does not keep the bytes: whoever feeds it holds the
//! buffers and reads the span from them. To write a value, the emitter is
//! given the bytes its spans are counted in.
//!
//! A payload too large to hold is read with
//! [`Bytes`](crate::parse::Bytes) after a layout for its header, which
//! gives the payload out piece by piece.

use crate::view::{Name, Place, Value, View, laid_out};

use core::convert::Infallible;
use core::fmt;
use core::marker::PhantomData;

use crate::emit::{Emit, PutArray, PutBytes, PutUint};
use crate::error::Flaw;
use crate::parse::{Array, Endian, Fed, Parse, Seq, Span, Uint, UintError, rest};

impl From<UintError> for Flaw {
    fn from(error: UintError) -> Flaw {
        match error {
            UintError::Large => Flaw::Long,
            UintError::Cut => Flaw::Cut,
        }
    }
}

impl From<Infallible> for Flaw {
    fn from(never: Infallible) -> Flaw {
        match never {}
    }
}

/// A wire type: something a `layout!` field can carry. `layout!` implements
/// it for every struct and enum it writes, so a layout nests in another.
pub trait Layout {
    /// What a struct holds for a field of this type.
    type Value: Copy;
    /// Each way bytes can fail to be a value, or a value to be written.
    type Error: From<Flaw>;
    /// The state machine that reads one value.
    type Parser: for<'a> Parse<Out<'a> = Self::Value, Error: Into<Self::Error>>;
    /// The state machine that writes one value. It borrows the bytes that
    /// payload spans are counted in.
    type Emitter<'a>: Emit;
    /// A value to hold a field's place until it is read.
    const EMPTY: Self::Value;

    /// A parser at the start of a value.
    fn parser() -> Self::Parser;

    /// An emitter with all of `value` left to write. The value's spans are
    /// counted in `bytes`. A value its parser would refuse is refused
    /// here, so the emitter cannot fail.
    fn emitter<'a>(value: &Self::Value, bytes: &'a [u8]) -> Result<Self::Emitter<'a>, Self::Error>;

    /// The count of bytes `value` is written in.
    fn size(value: &Self::Value) -> usize;

    /// The value with its spans counted from a point `by` bytes earlier.
    fn shifted(value: Self::Value, by: usize) -> Result<Self::Value, Flaw>;

    /// Shows `value` to a view, as the field `name`. The value's first
    /// byte is at position `at`, and each field is placed by the sizes of
    /// the fields before it, so a value can be shown where it was read or
    /// where it will be written. The value's spans are counted in `bytes`.
    fn show<V: View>(value: &Self::Value, name: Name, at: usize, bytes: &[u8], view: &mut V);
}

/// The span of `size` bytes from position `at`.
#[doc(hidden)]
pub const fn span_at(at: usize, size: usize) -> Span {
    Span {
        start: at,
        end: at.saturating_add(size),
    }
}

/// The bytes at `span` of `bytes`, as a view shows them.
fn payload(span: Span, bytes: &[u8]) -> Value<'_> {
    match span.of(bytes) {
        Some(payload) => Value::Bytes(payload),
        None => Value::Missing,
    }
}

impl Layout for u8 {
    type Value = u8;
    type Error = Flaw;
    type Parser = Uint<1, crate::parse::Be, u8>;
    type Emitter<'a> = PutUint<1, crate::parse::Be>;
    const EMPTY: u8 = 0;

    fn parser() -> Self::Parser {
        Uint::new()
    }

    fn emitter<'a>(value: &u8, _: &'a [u8]) -> Result<Self::Emitter<'a>, Flaw> {
        Ok(PutUint::new(u64::from(*value)))
    }

    fn size(_: &u8) -> usize {
        1
    }

    fn shifted(value: u8, _: usize) -> Result<u8, Flaw> {
        Ok(value)
    }

    fn show<V: View>(value: &u8, name: Name, at: usize, _: &[u8], view: &mut V) {
        view.field(name, span_at(at, 1), Value::Number(u128::from(*value)));
    }
}

/// The wire type of a number `T` in byte order `E`. `layout!` writes it for
/// `u16 be` and the like.
#[derive(Clone, Copy, Debug)]
pub struct Int<T, E>(PhantomData<(T, E)>);

macro_rules! ints {
    ($($ty:ty = $width:literal),*) => {$(
        impl<E: Endian> Layout for Int<$ty, E> {
            type Value = $ty;
            type Error = Flaw;
            type Parser = Uint<$width, E, $ty>;
            type Emitter<'a> = PutUint<$width, E>;
            const EMPTY: $ty = 0;

            fn parser() -> Self::Parser {
                Uint::new()
            }

            fn emitter<'a>(value: &$ty, _: &'a [u8]) -> Result<Self::Emitter<'a>, Flaw> {
                Ok(PutUint::new(u64::from(*value)))
            }

            fn size(_: &$ty) -> usize {
                $width
            }

            fn shifted(value: $ty, _: usize) -> Result<$ty, Flaw> {
                Ok(value)
            }

            fn show<V: View>(value: &$ty, name: Name, at: usize, _: &[u8], view: &mut V) {
                view.field(name, span_at(at, $width), Value::Number(u128::from(*value)));
            }
        }
    )*};
}
ints!(u16 = 2, u32 = 4, u64 = 8);

impl<const N: usize> Layout for [u8; N] {
    type Value = [u8; N];
    type Error = Flaw;
    type Parser = Array<N>;
    type Emitter<'a> = PutArray<N>;
    const EMPTY: [u8; N] = [0; N];

    fn parser() -> Self::Parser {
        Array::new()
    }

    fn emitter<'a>(value: &[u8; N], _: &'a [u8]) -> Result<Self::Emitter<'a>, Flaw> {
        Ok(PutArray::new(*value))
    }

    fn size(_: &[u8; N]) -> usize {
        N
    }

    fn shifted(value: [u8; N], _: usize) -> Result<[u8; N], Flaw> {
        Ok(value)
    }

    fn show<V: View>(value: &[u8; N], name: Name, at: usize, _: &[u8], view: &mut V) {
        view.field(name, span_at(at, N), Value::Bytes(value));
    }
}

fn shifted_span(span: Span, by: usize) -> Result<Span, Flaw> {
    span.shifted(by).ok_or(Flaw::Long)
}

/// The wire type of bytes after their length, which has wire type `P`.
/// `layout!` writes it for `bytes(u8)` and the like.
#[derive(Clone, Copy, Debug)]
pub struct Prefixed<P>(PhantomData<P>);

/// The parser for [`Prefixed`]: it reads the length, then counts the bytes
/// past without keeping them, and gives their span.
pub struct Counted<P: Layout> {
    pub(crate) length: P::Parser,
    pub(crate) head: usize,
    pub(crate) count: usize,
    pub(crate) left: Option<usize>,
    pub(crate) given: bool,
}

impl<P: Layout<Error = Flaw>> Parse for Counted<P>
where
    P::Value: Into<u64> + TryFrom<u64>,
{
    type Out<'a> = Span;
    type Error = Flaw;

    #[inline]
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Span>), Flaw> {
        if self.given {
            return Ok((0, Fed::Nothing));
        }
        let mut used = 0;
        let left = match self.left {
            Some(left) => left,
            None => {
                let (count, fed) = self.length.feed(input).map_err(Into::into)?;
                used = count;
                self.head = self.head.checked_add(count).ok_or(Flaw::Long)?;
                let Fed::Last(length) = fed else {
                    return Ok((used, Fed::Nothing));
                };
                self.count = usize::try_from(length.into()).map_err(|_| Flaw::Long)?;
                self.count
            }
        };
        let take = left.min(input.len().saturating_sub(used));
        let used = used.saturating_add(take);
        let left = left.saturating_sub(take);
        self.left = Some(left);
        if left != 0 {
            return Ok((used, Fed::Nothing));
        }
        let start = self.head;
        let end = start.checked_add(self.count).ok_or(Flaw::Long)?;
        self.given = true;
        Ok((used, Fed::Last(Span { start, end })))
    }

    fn end(&mut self) -> Result<Option<Span>, Flaw> {
        if self.given {
            Ok(None)
        } else if self.left.is_some() || self.head != 0 {
            Err(Flaw::Cut)
        } else {
            self.length.end().map_err(Into::into).map(|_| None)
        }
    }

    fn reset(&mut self) {
        self.length.reset();
        self.head = 0;
        self.count = 0;
        self.left = None;
        self.given = false;
    }

    fn show<V: View>(&self, found: &Span, place: Place<'_>, view: &mut V) {
        laid_out::<Prefixed<P>, V>(found, Name::Is("bytes"), place, view);
    }
}

impl<P: Layout<Error = Flaw>> Layout for Prefixed<P>
where
    P::Value: Into<u64> + TryFrom<u64>,
{
    type Value = Span;
    type Error = Flaw;
    type Parser = Counted<P>;
    type Emitter<'a> = Seq<P::Emitter<'a>, PutBytes<'a>>;
    const EMPTY: Span = Span::EMPTY;

    fn parser() -> Self::Parser {
        Counted {
            length: P::parser(),
            head: 0,
            count: 0,
            left: None,
            given: false,
        }
    }

    fn emitter<'a>(value: &Span, bytes: &'a [u8]) -> Result<Self::Emitter<'a>, Flaw> {
        let payload = value.of(bytes).ok_or(Flaw::Span)?;
        let length = u64::try_from(payload.len()).map_err(|_| Flaw::Size)?;
        let length = P::Value::try_from(length).map_err(|_| Flaw::Size)?;
        Ok(Seq::new(
            P::emitter(&length, bytes)?,
            PutBytes::new(payload),
        ))
    }

    fn size(value: &Span) -> usize {
        P::size(&P::EMPTY).saturating_add(value.len())
    }

    fn shifted(value: Span, by: usize) -> Result<Span, Flaw> {
        shifted_span(value, by)
    }

    /// A group of two fields: the length, then the bytes.
    fn show<V: View>(value: &Span, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        let head = P::size(&P::EMPTY);
        view.open(name, span_at(at, Self::size(value)));
        view.field(
            Name::Is("length"),
            span_at(at, head),
            Value::Number(value.len() as u128),
        );
        view.field(
            Name::Is("bytes"),
            span_at(at.saturating_add(head), value.len()),
            payload(*value, bytes),
        );
        view.close();
    }
}

/// The wire type of every byte to the end. `layout!` writes it for `bytes`.
#[derive(Clone, Copy, Debug)]
pub struct ToEnd;

/// The parser for [`ToEnd`]: it counts every byte past without keeping it,
/// and gives their span when the input ends.
#[derive(Clone, Copy, Debug)]
pub struct Tail {
    pub(crate) len: usize,
    pub(crate) given: bool,
}

impl Parse for Tail {
    type Out<'a> = Span;
    type Error = Flaw;

    #[inline]
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Span>), Flaw> {
        if self.given {
            return Ok((0, Fed::Nothing));
        }
        self.len = self.len.checked_add(input.len()).ok_or(Flaw::Long)?;
        Ok((input.len(), Fed::Nothing))
    }

    fn end(&mut self) -> Result<Option<Span>, Flaw> {
        if self.given {
            return Ok(None);
        }
        self.given = true;
        Ok(Some(Span {
            start: 0,
            end: self.len,
        }))
    }

    fn reset(&mut self) {
        self.len = 0;
        self.given = false;
    }

    fn show<V: View>(&self, found: &Span, place: Place<'_>, view: &mut V) {
        laid_out::<ToEnd, V>(found, Name::Is("bytes"), place, view);
    }
}

impl Layout for ToEnd {
    type Value = Span;
    type Error = Flaw;
    type Parser = Tail;
    type Emitter<'a> = PutBytes<'a>;
    const EMPTY: Span = Span::EMPTY;

    fn parser() -> Tail {
        Tail {
            len: 0,
            given: false,
        }
    }

    fn emitter<'a>(value: &Span, bytes: &'a [u8]) -> Result<PutBytes<'a>, Flaw> {
        Ok(PutBytes::new(value.of(bytes).ok_or(Flaw::Span)?))
    }

    fn size(value: &Span) -> usize {
        value.len()
    }

    fn shifted(value: Span, by: usize) -> Result<Span, Flaw> {
        shifted_span(value, by)
    }

    fn show<V: View>(value: &Span, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        view.field(name, span_at(at, value.len()), payload(*value, bytes));
    }
}

/// The wire type of one `T` after another. `layout!` writes it for
/// `list(T)` and `list(T; count)`.
#[derive(Clone, Copy, Debug)]
pub struct ListOf<T>(PhantomData<T>);

/// A list of values of wire type `T`: where its bytes are in the message,
/// and how many values they hold. The values are read from the bytes with
/// [`List::items`].
pub struct List<T> {
    /// The bytes of every value, counted from the first byte of the
    /// outermost message.
    pub span: Span,
    /// The count of values.
    pub count: usize,
    item: PhantomData<fn() -> T>,
}

impl<T> List<T> {
    /// A list of no values.
    pub const EMPTY: List<T> = List::new(Span::EMPTY, 0);

    /// The list of `count` values whose bytes are at `span`.
    pub const fn new(span: Span, count: usize) -> Self {
        List {
            span,
            count,
            item: PhantomData,
        }
    }
}

impl<T: Layout> List<T> {
    /// The values, read from `bytes`, which the list's span is counted in.
    pub fn items<'a>(&self, bytes: &'a [u8]) -> Items<'a, T> {
        Items {
            parser: T::parser(),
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
        f.debug_struct("List")
            .field("span", &self.span)
            .field("count", &self.count)
            .finish()
    }
}

/// The values of a [`List`], read one at a time from its bytes. It stops
/// early if the bytes are not the ones the list was read from.
pub struct Items<'a, T: Layout> {
    parser: T::Parser,
    rest: &'a [u8],
    at: usize,
    left: usize,
}

impl<T: Layout> Iterator for Items<'_, T> {
    type Item = T::Value;

    fn next(&mut self) -> Option<T::Value> {
        self.left = self.left.checked_sub(1)?;
        self.parser.reset();
        let (used, fed) = self.parser.feed(self.rest).ok()?;
        let value = match fed {
            Fed::Last(value) => value,
            _ => self.parser.end().ok()??,
        };
        let value = T::shifted(value, self.at).ok()?;
        self.rest = rest(self.rest, used);
        self.at = self.at.checked_add(used)?;
        Some(value)
    }
}

/// The parser for [`ListOf`]: it reads one value after another without
/// keeping them, and gives the span of their bytes and their count.
pub struct Listed<T: Layout> {
    pub(crate) part: T::Parser,
    pub(crate) count: Option<usize>,
    pub(crate) done: usize,
    pub(crate) used: usize,
    pub(crate) inside: usize,
    pub(crate) given: bool,
}

impl<T: Layout> Listed<T> {
    /// Says how many values the list has. Without it the list runs to the
    /// end.
    pub fn set_count(&mut self, count: usize) {
        self.count = Some(count);
    }

    fn list(&mut self) -> List<T> {
        self.given = true;
        List::new(
            Span {
                start: 0,
                end: self.used,
            },
            self.done,
        )
    }
}

impl<T: Layout> Parse for Listed<T> {
    type Out<'a> = List<T>;
    type Error = T::Error;

    #[inline]
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<List<T>>), T::Error> {
        if self.given {
            return Ok((0, Fed::Nothing));
        }
        let mut used = 0usize;
        loop {
            if self.count.is_some_and(|count| self.done >= count) {
                return Ok((used, Fed::Last(self.list())));
            }
            let more = rest(input, used);
            if more.is_empty() {
                return Ok((used, Fed::Nothing));
            }
            let (count, fed) = self.part.feed(more).map_err(Into::into)?;
            used = used.saturating_add(count);
            self.used = self.used.checked_add(count).ok_or(Flaw::Long)?;
            self.inside = self.inside.saturating_add(count);
            if !fed.is_last() {
                return Ok((used, Fed::Nothing));
            }
            if self.inside == 0 {
                return Err(Flaw::Empty.into());
            }
            self.inside = 0;
            self.done = self.done.saturating_add(1);
            self.part.reset();
        }
    }

    fn end(&mut self) -> Result<Option<List<T>>, T::Error> {
        if self.given {
            return Ok(None);
        }
        match self.count {
            Some(count) if self.done >= count => Ok(Some(self.list())),
            Some(_) if self.used == 0 => Ok(None),
            Some(_) => Err(Flaw::Cut.into()),
            None => {
                if self.inside != 0 {
                    match self.part.end().map_err(Into::into)? {
                        Some(_) => self.done = self.done.saturating_add(1),
                        None => return Err(Flaw::Cut.into()),
                    }
                }
                Ok(Some(self.list()))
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
    }

    fn show<V: View>(&self, found: &Self::Out<'_>, place: Place<'_>, view: &mut V) {
        laid_out::<ListOf<T>, V>(found, Name::Is("list"), place, view);
    }
}

impl<T: Layout> Layout for ListOf<T> {
    type Value = List<T>;
    type Error = T::Error;
    type Parser = Listed<T>;
    type Emitter<'a> = PutBytes<'a>;
    const EMPTY: List<T> = List::EMPTY;

    fn parser() -> Listed<T> {
        Listed {
            part: T::parser(),
            count: None,
            done: 0,
            used: 0,
            inside: 0,
            given: false,
        }
    }

    /// The bytes at the list's span are written as they are, after a check
    /// that they hold the list's count of values and nothing else.
    fn emitter<'a>(value: &List<T>, bytes: &'a [u8]) -> Result<PutBytes<'a>, T::Error> {
        let items = value.span.of(bytes).ok_or(Flaw::Span)?;
        let mut parser = Self::parser();
        let (used, _) = parser.feed(items)?;
        match parser.end()? {
            Some(list) if used == items.len() && list.count == value.count => {
                Ok(PutBytes::new(items))
            }
            _ => Err(Flaw::Size.into()),
        }
    }

    fn size(value: &List<T>) -> usize {
        value.span.len()
    }

    fn shifted(value: List<T>, by: usize) -> Result<List<T>, Flaw> {
        Ok(List::new(shifted_span(value.span, by)?, value.count))
    }

    /// A group with each value inside it, named by its place.
    fn show<V: View>(value: &List<T>, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        view.open(name, span_at(at, value.span.len()));
        let mut at = at;
        for (nth, item) in value.items(bytes).enumerate() {
            T::show(&item, Name::Nth(nth), at, bytes, view);
            at = at.saturating_add(T::size(&item));
        }
        view.close();
    }
}

/// The bits of `number` that are `width` wide and have `below` bits under
/// them. `layout!` uses it.
#[doc(hidden)]
pub const fn bits_of(number: u64, below: u32, width: u32) -> u64 {
    let field = match number.checked_shr(below) {
        Some(field) => field,
        None => 0,
    };
    field & most_in(width)
}

/// `field` with `below` bits under it. `layout!` uses it.
#[doc(hidden)]
pub const fn bits_at(field: u64, below: u32) -> u64 {
    match field.checked_shl(below) {
        Some(placed) => placed,
        None => 0,
    }
}

/// The largest number `width` bits hold. `layout!` uses it.
#[doc(hidden)]
pub const fn most_in(width: u32) -> u64 {
    match 1u64.checked_shl(width) {
        Some(above) => above.wrapping_sub(1),
        None => u64::MAX,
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

/// Declares a fixed layout. From a struct whose fields carry wire types it
/// writes the struct, its parser and its emitter. From a struct over a
/// number it writes the
/// bits of that number the same way, and from an enum over a tag a tagged
/// choice. The [module](mod@crate::layout) lists the wire types and shows each
/// form. A layout has at least one field or choice, and each ends with a
/// comma.
#[macro_export]
macro_rules! layout {
    // The forms, and the error each has: `Flaw`, or the type after `else`.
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

    (@names $head:tt [$({ $m:tt $field:ident $($more:tt)* })+] $all:tt $kept:tt) => {
        $crate::layout!(@build $head [$($field)+] $all $kept);
    };

    // Every field has its type and its place: write the struct and its two
    // machines. The first list has every field on the wire. The second
    // leaves out the lengths, which the struct does not hold.
    (@build [[$(#[$meta:meta])*] $vis:vis $name:ident [$error:ty]] $names:tt
        [$({ [$(#[$m:meta])*] $field:ident [$wire:ty] $role:tt $count:tt $rule:tt })+]
        [$({ [$(#[$km:meta])*] $keep:ident [$kwire:ty] })+]) => {
        $(#[$meta])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        $vis struct $name {
            $( $(#[$km])* pub $keep: <$kwire as $crate::layout::Layout>::Value, )+
        }

        const _: () = {
            use $crate::emit::Emit;
            use $crate::error::Flaw;
            use $crate::layout::Layout;
            use $crate::parse::{Fed, Parse};

            // The place of each field, in order.
            #[allow(non_camel_case_types)]
            enum At { $($field,)+ }

            // One past the last field: the value has been given.
            const DONE: usize = [$(At::$field as usize,)+].len();

            // Every field read so far, the lengths among them.
            #[derive(Clone, Copy)]
            struct Seen { $($field: <$wire as Layout>::Value,)+ }

            const NOTHING: Seen = Seen { $($field: <$wire as Layout>::EMPTY,)+ };

            struct Parts { $($field: <$wire as Layout>::Parser,)+ }

            /// Reads one field after another. `at` is the field being
            /// read, `used` the bytes of the message read so far, `base`
            /// where the field being read began, and `left` the bytes
            /// still to come of the length that covers it.
            pub struct Parser {
                at: usize,
                used: usize,
                base: usize,
                left: usize,
                seen: Seen,
                parts: Parts,
            }

            impl Parser {
                fn value(&mut self) -> $name {
                    self.at = DONE;
                    $name { $($keep: self.seen.$keep,)+ }
                }
            }

            impl Parse for Parser {
                type Out<'a> = $name;
                type Error = $error;

                #[inline]
                #[allow(unused_variables)]
                fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<$name>), $error> {
                    if self.at >= DONE {
                        return Ok((0, Fed::Nothing));
                    }
                    let mut used = 0usize;
                    $(
                        if self.at == At::$field as usize {
                            $crate::layout!(@count $count self $field);
                            let rest = $crate::parse::rest(input, used);
                            let window = $crate::layout!(@window $role self rest);
                            let (count, fed) = self.parts.$field.feed(window).map_err(|error| {
                                <$error>::from(Into::<<$wire as Layout>::Error>::into(error))
                            })?;
                            used = used.saturating_add(count);
                            self.used = self.used.checked_add(count).ok_or(Flaw::Long)?;
                            $crate::layout!(@spend $role self count);
                            let found = match fed {
                                Fed::Last(found) => found,
                                _ => $crate::layout!(@starved $role self $field [$wire] [$error]
                                    used),
                            };
                            $crate::layout!(@settle self $names $field [$wire] $role $rule found);
                        }
                    )+
                    Ok((used, Fed::Last(self.value())))
                }

                #[allow(unused_variables)]
                fn end(&mut self) -> Result<Option<$name>, $error> {
                    if self.at >= DONE {
                        return Ok(None);
                    }
                    $(
                        if self.at == At::$field as usize {
                            $crate::layout!(@count $count self $field);
                            let found = match self.parts.$field.end().map_err(|error| {
                                <$error>::from(Into::<<$wire as Layout>::Error>::into(error))
                            })? {
                                Some(found) => found,
                                None if self.used == 0 => return Ok(None),
                                None => return Err(<$error>::from(Flaw::Cut)),
                            };
                            $crate::layout!(@ended $role self [$error]);
                            $crate::layout!(@settle self $names $field [$wire] $role $rule found);
                        }
                    )+
                    Ok(Some(self.value()))
                }

                fn reset(&mut self) {
                    self.at = 0;
                    self.used = 0;
                    self.base = 0;
                    self.left = 0;
                    $( self.parts.$field.reset(); )+
                }

                fn show<V: $crate::view::View>(
                    &self,
                    found: &$name,
                    place: $crate::view::Place<'_>,
                    view: &mut V,
                ) {
                    let name = $crate::view::Name::Is(stringify!($name));
                    $crate::view::laid_out::<$name, V>(found, name, place, view);
                }

}

            struct Writers<'a> {
                $($field: <$wire as Layout>::Emitter<'a>,)+
            }

            /// Writes one field after another. `at` is the field being
            /// written.
            pub struct Emitter<'a> {
                at: usize,
                parts: Writers<'a>,
            }

            impl Emit for Emitter<'_> {
                #[inline]
                fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
                    let mut written = 0usize;
                    $(
                        if self.at == At::$field as usize {
                            let (count, done) =
                                self.parts.$field.emit($crate::emit::room(out, written));
                            written = written.saturating_add(count);
                            if !done {
                                return (written, false);
                            }
                            self.at = self.at.saturating_add(1);
                        }
                    )+
                    (written, true)
                }
            }

            impl Layout for $name {
                type Value = $name;
                type Error = $error;
                type Parser = Parser;
                type Emitter<'a> = Emitter<'a>;
                const EMPTY: $name = $name { $($keep: <$kwire as Layout>::EMPTY,)+ };

                fn parser() -> Parser {
                    Parser {
                        at: 0,
                        used: 0,
                        base: 0,
                        left: 0,
                        seen: NOTHING,
                        parts: Parts { $($field: <$wire as Layout>::parser(),)+ },
                    }
                }

                #[allow(unused_variables, unused_mut, unused_assignments)]
                fn emitter<'a>(value: &$name, bytes: &'a [u8]) -> Result<Emitter<'a>, $error> {
                    let mut seen = NOTHING;
                    $( seen.$keep = value.$keep; )+
                    // Each length is the size of the fields it covers.
                    let mut covered = [0usize; DONE];
                    let mut open = 0usize;
                    $( $crate::layout!(@measure $role covered open seen $field [$wire]); )+
                    $( $crate::layout!(@length $role covered seen $field); )+
                    $( $crate::layout!(@agree $count seen $field); )+
                    $({
                        $crate::layout!(@bind seen $names);
                        $crate::layout!(@check $rule $field);
                    })+
                    Ok(Emitter {
                        at: 0,
                        parts: Writers {
                            $($field: <$wire as Layout>::emitter(&seen.$field, bytes)
                                .map_err(<$error>::from)?,)+
                        },
                    })
                }

                fn size(value: &$name) -> usize {
                    0usize
                        $(.saturating_add($crate::layout!(@size $role value $field [$wire])))+
                }

                fn shifted(value: $name, by: usize) -> Result<$name, Flaw> {
                    Ok($name { $($keep: <$kwire as Layout>::shifted(value.$keep, by)?,)+ })
                }

                /// A group with each field inside it, the lengths among
                /// them, in the order they are on the wire.
                #[allow(unused_variables, unused_mut, unused_assignments)]
                fn show<V: $crate::view::View>(
                    value: &$name,
                    name: $crate::view::Name,
                    at: usize,
                    bytes: &[u8],
                    view: &mut V,
                ) {
                    view.open(name, $crate::layout::span_at(at, <$name as Layout>::size(value)));
                    // Each length is the size of the fields it covers.
                    let mut covered = [0usize; DONE];
                    let mut open = 0usize;
                    $( $crate::layout!(@measure $role covered open value $field [$wire]); )+
                    let mut at = at;
                    $( $crate::layout!(@show $role covered value $field [$wire] at bytes view); )+
                    view.close();
                }
            }


        };
    };

    // A length shows the size of what it covers. Any other field shows
    // its value. Each moves the place on by its own size.
    (@show opens $covered:ident $value:ident $field:ident [$wire:ty]
        $at:ident $bytes:ident $view:ident) => {
        let width = <$wire as Layout>::size(&<$wire as Layout>::EMPTY);
        let length = match $covered.get(At::$field as usize) {
            Some(&sum) => sum,
            None => 0,
        };
        $view.field(
            $crate::view::Name::Is(stringify!($field)),
            $crate::layout::span_at($at, width),
            $crate::view::Value::Number(length as u128),
        );
        $at = $at.saturating_add(width);
    };
    (@show $other:ident $covered:ident $value:ident $field:ident [$wire:ty]
        $at:ident $bytes:ident $view:ident) => {
        <$wire as Layout>::show(
            &$value.$field,
            $crate::view::Name::Is(stringify!($field)),
            $at,
            $bytes,
            $view,
        );
        $at = $at.saturating_add(<$wire as Layout>::size(&$value.$field));
    };

    // A counted list is told its count, from the field that holds it.
    (@count none $this:ident $field:ident) => {};
    (@count [$count:ident] $this:ident $field:ident) => {
        $this.parts.$field.set_count(
            usize::try_from($this.seen.$count).map_err(|_| Flaw::Long)?,
        );
    };

    // A covered field sees no more input than its length has left.
    (@window plain $this:ident $rest:ident) => { $rest };
    (@window opens $this:ident $rest:ident) => { $rest };
    (@window $covered:ident $this:ident $rest:ident) => {
        match $rest.get(..$this.left) {
            Some(window) => window,
            None => $rest,
        }
    };

    (@spend plain $this:ident $count:ident) => {};
    (@spend opens $this:ident $count:ident) => {};
    (@spend $covered:ident $this:ident $count:ident) => {
        $this.left = $this.left.saturating_sub($count);
    };

    // A field that has not ended waits for input. A covered field whose
    // length has run out is told its input is over instead.
    (@starved plain $this:ident $field:ident [$wire:ty] [$error:ty] $used:ident) => {
        return Ok(($used, Fed::Nothing))
    };
    (@starved opens $this:ident $field:ident [$wire:ty] [$error:ty] $used:ident) => {
        return Ok(($used, Fed::Nothing))
    };
    (@starved $covered:ident $this:ident $field:ident [$wire:ty] [$error:ty] $used:ident) => {{
        if $this.left != 0 {
            return Ok(($used, Fed::Nothing));
        }
        match $this.parts.$field.end().map_err(|error| {
            <$error>::from(Into::<<$wire as Layout>::Error>::into(error))
        })? {
            Some(found) => found,
            None => return Err(<$error>::from(Flaw::Short)),
        }
    }};

    // The input cannot end while a length still has bytes to come.
    (@ended plain $this:ident [$error:ty]) => {};
    (@ended opens $this:ident [$error:ty]) => {};
    (@ended $covered:ident $this:ident [$error:ty]) => {
        if $this.left != 0 {
            return Err(<$error>::from(Flaw::Cut));
        }
    };

    // A field has arrived: place its spans in the message, check its rule,
    // and move to the next field.
    (@settle $this:ident $names:tt $field:ident [$wire:ty] $role:tt $rule:tt $found:ident) => {
        $this.seen.$field = <$wire as Layout>::shifted($found, $this.base)?;
        {
            let seen = $this.seen;
            $crate::layout!(@bind seen $names);
            $crate::layout!(@check $rule $field);
        }
        $crate::layout!(@role $role $this $field);
        $this.base = $this.used;
        $this.at = $this.at.saturating_add(1);
    };

    (@bind $seen:ident [$($field:ident)+]) => {
        $( let $field = $seen.$field; )+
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
        $this.left = usize::try_from($this.seen.$field).map_err(|_| Flaw::Long)?;
    };
    (@role closes $this:ident $field:ident) => {
        if $this.left != 0 {
            return Err(Flaw::Spare.into());
        }
    };

    // Writing: add up what each length covers, then make each length.
    (@measure plain $covered:ident $open:ident $seen:ident $field:ident [$wire:ty]) => {};
    (@measure opens $covered:ident $open:ident $seen:ident $field:ident [$wire:ty]) => {
        $open = At::$field as usize;
    };
    (@measure $inside:ident $covered:ident $open:ident $seen:ident $field:ident [$wire:ty]) => {
        if let Some(sum) = $covered.get_mut($open) {
            *sum = sum.saturating_add(<$wire as Layout>::size(&$seen.$field));
        }
    };

    (@length opens $covered:ident $seen:ident $field:ident) => {
        $seen.$field = $covered
            .get(At::$field as usize)
            .and_then(|&sum| sum.try_into().ok())
            .ok_or(Flaw::Size)?;
    };
    (@length $other:ident $covered:ident $seen:ident $field:ident) => {};

    (@agree none $seen:ident $field:ident) => {};
    (@agree [$count:ident] $seen:ident $field:ident) => {
        if usize::try_from($seen.$count).ok() != Some($seen.$field.count) {
            return Err(Flaw::Size.into());
        }
    };

    (@size opens $value:ident $field:ident [$wire:ty]) => {
        <$wire as Layout>::size(&<$wire as Layout>::EMPTY)
    };
    (@size $other:ident $value:ident $field:ident [$wire:ty]) => {
        <$wire as Layout>::size(&$value.$field)
    };

    // The bits of one number, most significant first.
    (@bits [[$(#[$meta:meta])*] $vis:vis $name:ident [$error:ty]] [$int:ident] [$wire:ty]
        $( $(#[$m:meta])* $field:ident : $width:literal $(where $rule:tt)* , )+) => {
        $(#[$meta])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        $vis struct $name {
            $( $(#[$m])* pub $field: $int, )+
        }

        const _: () = {
            use $crate::error::Flaw;
            use $crate::layout::Layout;
            use $crate::parse::{Fed, Parse};

            const WIDTHS: &[u32] = &[$($width),+];
            const BITS: u32 = <$int>::BITS;
            const _: () = {
                let mut sum = 0u32;
                let mut place = 0usize;
                while place < WIDTHS.len() {
                    assert!(WIDTHS[place] >= 1, "a field has at least one bit");
                    sum += WIDTHS[place];
                    place += 1;
                }
                assert!(sum == BITS, "the fields take every bit of the number");
            };

            /// Reads the number, then takes it apart.
            pub struct Parser {
                number: <$wire as Layout>::Parser,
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
            }

            impl Parse for Parser {
                type Out<'a> = $name;
                type Error = $error;

                #[inline]
                fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<$name>), $error> {
                    let (used, fed) = self.number.feed(input).map_err(|error| {
                        <$error>::from(Into::<Flaw>::into(error))
                    })?;
                    Ok(match fed {
                        Fed::Last(number) => (used, Fed::Last(Parser::split(number)?)),
                        _ => (used, Fed::Nothing),
                    })
                }

                fn end(&mut self) -> Result<Option<$name>, $error> {
                    match self.number.end() {
                        Ok(_) => Ok(None),
                        Err(error) => Err(<$error>::from(Into::<Flaw>::into(error))),
                    }
                }

                fn reset(&mut self) {
                    self.number.reset();
                }

                fn show<V: $crate::view::View>(
                    &self,
                    found: &$name,
                    place: $crate::view::Place<'_>,
                    view: &mut V,
                ) {
                    let name = $crate::view::Name::Is(stringify!($name));
                    $crate::view::laid_out::<$name, V>(found, name, place, view);
                }

}

            impl Layout for $name {
                type Value = $name;
                type Error = $error;
                type Parser = Parser;
                type Emitter<'a> = <$wire as Layout>::Emitter<'a>;
                const EMPTY: $name = $name { $($field: 0,)+ };

                fn parser() -> Parser {
                    Parser { number: <$wire as Layout>::parser() }
                }

                #[allow(unused_variables, unused_assignments)]
                fn emitter<'a>(
                    value: &$name,
                    bytes: &'a [u8],
                ) -> Result<Self::Emitter<'a>, $error> {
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
                    <$wire as Layout>::emitter(&(number as $int), bytes).map_err(<$error>::from)
                }

                fn size(_: &$name) -> usize {
                    (BITS / 8) as usize
                }

                fn shifted(value: $name, _: usize) -> Result<$name, Flaw> {
                    Ok(value)
                }

                /// A group over the number's bytes, with each field
                /// inside it as bits of the number.
                #[allow(unused_assignments)]
                fn show<V: $crate::view::View>(
                    value: &$name,
                    name: $crate::view::Name,
                    at: usize,
                    _: &[u8],
                    view: &mut V,
                ) {
                    let span = $crate::layout::span_at(at, (BITS / 8) as usize);
                    view.open(name, span);
                    let mut below = BITS;
                    $(
                        below = below.saturating_sub($width);
                        view.field(
                            $crate::view::Name::Is(stringify!($field)),
                            span,
                            $crate::view::Value::Bits {
                                value: u64::from(value.$field),
                                below,
                                width: $width,
                            },
                        );
                    )+
                    view.close();
                }
            }


        };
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
            $( $(#[$m])* $choice(<$wire as $crate::layout::Layout>::Value), )+
            $(
                /// A tag with the flag bit set: the tag without the bit,
                /// then what follows it.
                $flagged(
                    <$tag as $crate::layout::Layout>::Value,
                    <$fwire as $crate::layout::Layout>::Value,
                ),
            )?
            $(
                /// Any other tag, then what follows it.
                $other(
                    <$tag as $crate::layout::Layout>::Value,
                    <$owire as $crate::layout::Layout>::Value,
                ),
            )?
        }

        const _: () = {
            use $crate::emit::Emit;
            use $crate::error::Flaw;
            use $crate::layout::Layout;
            use $crate::parse::{Fed, Parse};

            type Tag = <$tag as Layout>::Value;

            // The tag, then the place of each choice, in order.
            enum At { Tag, $($choice,)+ $($flagged,)? $($other,)? }

            // The value has been given.
            const DONE: usize = usize::MAX;

            #[allow(non_snake_case)]
            struct Parts {
                $($choice: <$wire as Layout>::Parser,)+
                $($flagged: <$fwire as Layout>::Parser,)?
                $($other: <$owire as Layout>::Parser,)?
            }

            /// Reads the tag, then the choice it names. `at` is the place
            /// being read, `base` the length of the tag, and `tag` the tag
            /// once it is read, without its flag bit.
            pub struct Parser {
                at: usize,
                base: usize,
                tag: Tag,
                head: <$tag as Layout>::Parser,
                parts: Parts,
            }

            impl Parser {
                // The place a tag names.
                #[allow(unreachable_code)]
                fn place(&mut self, tag: Tag) -> Result<usize, $error> {
                    self.tag = tag;
                    $(
                        if tag & $bit != 0 {
                            self.tag = tag & !$bit;
                            return Ok(At::$flagged as usize);
                        }
                    )?
                    Ok(match tag {
                        $( $value => At::$choice as usize, )+
                        _ => {
                            $( return Ok(At::$other as usize); )?
                            return Err(<$error>::from(Flaw::Tag));
                        }
                    })
                }
            }

            impl Parse for Parser {
                type Out<'a> = $name;
                type Error = $error;

                #[inline]
                fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<$name>), $error> {
                    let mut used = 0usize;
                    if self.at == At::Tag as usize {
                        let (count, fed) = self.head.feed(input).map_err(|error| {
                            <$error>::from(Into::<<$tag as Layout>::Error>::into(error))
                        })?;
                        used = count;
                        self.base = self.base.checked_add(count).ok_or(Flaw::Long)?;
                        let Fed::Last(tag) = fed else {
                            return Ok((used, Fed::Nothing));
                        };
                        self.at = self.place(tag)?;
                    }
                    let rest = $crate::parse::rest(input, used);
                    $(
                        if self.at == At::$choice as usize {
                            let (count, fed) = self.parts.$choice.feed(rest).map_err(|error| {
                                <$error>::from(Into::<<$wire as Layout>::Error>::into(error))
                            })?;
                            let used = used.saturating_add(count);
                            let Fed::Last(found) = fed else {
                                return Ok((used, Fed::Nothing));
                            };
                            let found = <$wire as Layout>::shifted(found, self.base)?;
                            self.at = DONE;
                            return Ok((used, Fed::Last($name::$choice(found))));
                        }
                    )+
                    $(
                        if self.at == At::$flagged as usize {
                            let (count, fed) = self.parts.$flagged.feed(rest).map_err(|error| {
                                <$error>::from(Into::<<$fwire as Layout>::Error>::into(error))
                            })?;
                            let used = used.saturating_add(count);
                            let Fed::Last(found) = fed else {
                                return Ok((used, Fed::Nothing));
                            };
                            let found = <$fwire as Layout>::shifted(found, self.base)?;
                            self.at = DONE;
                            return Ok((used, Fed::Last($name::$flagged(self.tag, found))));
                        }
                    )?
                    $(
                        if self.at == At::$other as usize {
                            let (count, fed) = self.parts.$other.feed(rest).map_err(|error| {
                                <$error>::from(Into::<<$owire as Layout>::Error>::into(error))
                            })?;
                            let used = used.saturating_add(count);
                            let Fed::Last(found) = fed else {
                                return Ok((used, Fed::Nothing));
                            };
                            let found = <$owire as Layout>::shifted(found, self.base)?;
                            self.at = DONE;
                            return Ok((used, Fed::Last($name::$other(self.tag, found))));
                        }
                    )?
                    Ok((used, Fed::Nothing))
                }

                fn end(&mut self) -> Result<Option<$name>, $error> {
                    if self.at == At::Tag as usize {
                        return match self.head.end() {
                            Ok(_) => Ok(None),
                            Err(error) => Err(<$error>::from(
                                Into::<<$tag as Layout>::Error>::into(error),
                            )),
                        };
                    }
                    $(
                        if self.at == At::$choice as usize {
                            let found = self.parts.$choice.end().map_err(|error| {
                                <$error>::from(Into::<<$wire as Layout>::Error>::into(error))
                            })?.ok_or(Flaw::Cut)?;
                            let found = <$wire as Layout>::shifted(found, self.base)?;
                            self.at = DONE;
                            return Ok(Some($name::$choice(found)));
                        }
                    )+
                    $(
                        if self.at == At::$flagged as usize {
                            let found = self.parts.$flagged.end().map_err(|error| {
                                <$error>::from(Into::<<$fwire as Layout>::Error>::into(error))
                            })?.ok_or(Flaw::Cut)?;
                            let found = <$fwire as Layout>::shifted(found, self.base)?;
                            self.at = DONE;
                            return Ok(Some($name::$flagged(self.tag, found)));
                        }
                    )?
                    $(
                        if self.at == At::$other as usize {
                            let found = self.parts.$other.end().map_err(|error| {
                                <$error>::from(Into::<<$owire as Layout>::Error>::into(error))
                            })?.ok_or(Flaw::Cut)?;
                            let found = <$owire as Layout>::shifted(found, self.base)?;
                            self.at = DONE;
                            return Ok(Some($name::$other(self.tag, found)));
                        }
                    )?
                    Ok(None)
                }

                fn reset(&mut self) {
                    self.at = At::Tag as usize;
                    self.base = 0;
                    self.head.reset();
                    $( self.parts.$choice.reset(); )+
                    $( self.parts.$flagged.reset(); )?
                    $( self.parts.$other.reset(); )?
                }

                fn show<V: $crate::view::View>(
                    &self,
                    found: &$name,
                    place: $crate::view::Place<'_>,
                    view: &mut V,
                ) {
                    let name = $crate::view::Name::Is(stringify!($name));
                    $crate::view::laid_out::<$name, V>(found, name, place, view);
                }

}

            enum Writer<'a> {
                $($choice(<$wire as Layout>::Emitter<'a>),)+
                $($flagged(<$fwire as Layout>::Emitter<'a>),)?
                $($other(<$owire as Layout>::Emitter<'a>),)?
            }

            /// Writes the tag, then the choice.
            pub struct Emitter<'a> {
                tag: <$tag as Layout>::Emitter<'a>,
                tag_done: bool,
                choice: Writer<'a>,
            }

            impl Emit for Emitter<'_> {
                #[inline]
                fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
                    let mut written = 0usize;
                    if !self.tag_done {
                        let (count, done) = self.tag.emit(out);
                        if !done {
                            return (count, false);
                        }
                        written = count;
                        self.tag_done = true;
                    }
                    let room = $crate::emit::room(out, written);
                    let (count, done) = match &mut self.choice {
                        $( Writer::$choice(emitter) => emitter.emit(room), )+
                        $( Writer::$flagged(emitter) => emitter.emit(room), )?
                        $( Writer::$other(emitter) => emitter.emit(room), )?
                    };
                    (written.saturating_add(count), done)
                }
            }

            impl Layout for $name {
                type Value = $name;
                type Error = $error;
                type Parser = Parser;
                type Emitter<'a> = Emitter<'a>;
                const EMPTY: $name = $crate::layout!(@empty $name $($choice [$wire])+);

                fn parser() -> Parser {
                    Parser {
                        at: At::Tag as usize,
                        base: 0,
                        tag: <$tag as Layout>::EMPTY,
                        head: <$tag as Layout>::parser(),
                        parts: Parts {
                            $($choice: <$wire as Layout>::parser(),)+
                            $($flagged: <$fwire as Layout>::parser(),)?
                            $($other: <$owire as Layout>::parser(),)?
                        },
                    }
                }

                /// A tag is refused where its parser would read it as
                /// another choice: a flagged or other tag that names a
                /// choice, or that has the flag bit set.
                fn emitter<'a>(value: &$name, bytes: &'a [u8]) -> Result<Emitter<'a>, $error> {
                    // The flag bit, if tags have one, and whether a tag
                    // names a choice.
                    let flag: Tag = 0 $( | $bit )?;
                    let named = |tag: Tag| matches!(tag, $($value)|+);
                    let (tag, choice): (Tag, _) = match value {
                        $( $name::$choice(value) => (
                            $value,
                            Writer::$choice(<$wire as Layout>::emitter(value, bytes)
                                .map_err(<$error>::from)?),
                        ), )+
                        $( $name::$flagged(tag, value) => {
                            if tag & $bit != 0 {
                                return Err(<$error>::from(Flaw::Tag));
                            }
                            (
                                tag | $bit,
                                Writer::$flagged(<$fwire as Layout>::emitter(value, bytes)
                                    .map_err(<$error>::from)?),
                            )
                        } )?
                        $( $name::$other(tag, value) => {
                            if tag & flag != 0 || named(*tag) {
                                return Err(<$error>::from(Flaw::Tag));
                            }
                            (
                                *tag,
                                Writer::$other(<$owire as Layout>::emitter(value, bytes)
                                    .map_err(<$error>::from)?),
                            )
                        } )?
                    };
                    Ok(Emitter {
                        tag: <$tag as Layout>::emitter(&tag, bytes).map_err(<$error>::from)?,
                        tag_done: false,
                        choice,
                    })
                }

                fn size(value: &$name) -> usize {
                    <$tag as Layout>::size(&<$tag as Layout>::EMPTY).saturating_add(match value {
                        $( $name::$choice(value) => <$wire as Layout>::size(value), )+
                        $( $name::$flagged(_, value) => <$fwire as Layout>::size(value), )?
                        $( $name::$other(_, value) => <$owire as Layout>::size(value), )?
                    })
                }

                fn shifted(value: $name, by: usize) -> Result<$name, Flaw> {
                    Ok(match value {
                        $( $name::$choice(value) => {
                            $name::$choice(<$wire as Layout>::shifted(value, by)?)
                        } )+
                        $( $name::$flagged(tag, value) => {
                            $name::$flagged(tag, <$fwire as Layout>::shifted(value, by)?)
                        } )?
                        $( $name::$other(tag, value) => {
                            $name::$other(tag, <$owire as Layout>::shifted(value, by)?)
                        } )?
                    })
                }

                /// A group of two: the tag as it is on the wire, then the
                /// choice, under the choice's name.
                fn show<V: $crate::view::View>(
                    value: &$name,
                    name: $crate::view::Name,
                    at: usize,
                    bytes: &[u8],
                    view: &mut V,
                ) {
                    use $crate::view::{Name, Value};
                    let head = $crate::layout::span_at(
                        at,
                        <$tag as Layout>::size(&<$tag as Layout>::EMPTY),
                    );
                    view.open(name, $crate::layout::span_at(at, <$name as Layout>::size(value)));
                    match value {
                        $( $name::$choice(value) => {
                            let tag: Tag = $value;
                            view.field(Name::Is("tag"), head, Value::Number(u128::from(tag)));
                            <$wire as Layout>::show(
                                value, Name::Is(stringify!($choice)), head.end, bytes, view,
                            );
                        } )+
                        $( $name::$flagged(tag, value) => {
                            let tag: Tag = *tag | $bit;
                            view.field(Name::Is("tag"), head, Value::Number(u128::from(tag)));
                            <$fwire as Layout>::show(
                                value, Name::Is(stringify!($flagged)), head.end, bytes, view,
                            );
                        } )?
                        $( $name::$other(tag, value) => {
                            view.field(Name::Is("tag"), head, Value::Number(u128::from(*tag)));
                            <$owire as Layout>::show(
                                value, Name::Is(stringify!($other)), head.end, bytes, view,
                            );
                        } )?
                    }
                    view.close();
                }
            }


        };
    };

    (@empty $name:ident $first:ident [$wire:ty] $($rest:tt)*) => {
        $name::$first(<$wire as $crate::layout::Layout>::EMPTY)
    };
}
