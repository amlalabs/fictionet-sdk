//! Fixed layouts, declared.
//!
//! [`layout!`](crate::layout!) takes a struct whose fields carry wire
//! types. It writes the struct, a parser for it and an emitter for it, each
//! a state machine, and a Kani harness for the parser.
//!
//! ```
//! use fictionet_codec::layout;
//! use fictionet_codec::layout::Layout;
//! use fictionet_codec::parse::Parse;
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
//! assert!(matches!(parser.feed(&wire[..9]), Ok((9, None))));
//! let (used, found) = parser.feed(&wire[9..])?;
//! let record = found.ok_or(fictionet_codec::Invalid("cut short"))?;
//! assert_eq!(used, 7);
//! assert_eq!((record.kind, record.flags, record.serial), (7, 0x8001, 0x0102_0304));
//! // A payload field is a span of the message, counted from its first byte.
//! assert_eq!(record.name.of(&wire), Some(&b"hi"[..]));
//!
//! let mut out = [0; 16];
//! let (written, done) = Record::emitter(&record, &wire)?.emit(&mut out);
//! assert!(done);
//! assert_eq!(&out[..written], &wire);
//! # Ok::<(), fictionet_codec::Invalid>(())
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
//! | the name of another layout | that layout | its struct or enum |
//!
//! A tagged choice is an enum. Its tag is a number, and each choice is a
//! layout:
//!
//! ```
//! # use fictionet_codec::layout;
//! layout! {
//!     pub struct Ping {
//!         token: u32 be,
//!     }
//! }
//! layout! {
//!     pub struct Note {
//!         text: bytes(u16 be),
//!     }
//! }
//! layout! {
//!     /// What a peer sends.
//!     pub enum Message: u8 {
//!         Ping(Ping) = 1,
//!         Note(Note) = 2,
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

use core::marker::PhantomData;

use crate::emit::{Emit, PutArray, PutBytes, PutUint};
use crate::error::Invalid;
use crate::parse::{Array, Endian, Parse, Seq, Span, Uint};

/// A wire type: something a `layout!` field can carry. `layout!` implements
/// it for every struct and enum it writes, so a layout nests in another.
pub trait Layout {
    /// What a struct holds for a field of this type.
    type Value: Copy;
    /// The state machine that reads one value.
    type Parser: for<'a> Parse<Out<'a> = Self::Value>;
    /// The state machine that writes one value. It borrows the bytes that
    /// payload spans are counted in.
    type Emitter<'a>: Emit;
    /// A value to hold a field's place until it is read.
    const EMPTY: Self::Value;

    /// A parser at the start of a value.
    fn parser() -> Self::Parser;

    /// An emitter with all of `value` left to write. The value's spans are
    /// counted in `bytes`. A span outside `bytes`, or bytes too long for
    /// their length, are refused here, so the emitter cannot fail.
    fn emitter<'a>(value: &Self::Value, bytes: &'a [u8]) -> Result<Self::Emitter<'a>, Invalid>;

    /// The value with its spans counted from a point `by` bytes earlier.
    fn shifted(value: Self::Value, by: usize) -> Result<Self::Value, Invalid>;
}

impl Layout for u8 {
    type Value = u8;
    type Parser = Uint<1, crate::parse::Be, u8>;
    type Emitter<'a> = PutUint<1, crate::parse::Be>;
    const EMPTY: u8 = 0;

    fn parser() -> Self::Parser {
        Uint::new()
    }

    fn emitter<'a>(value: &u8, _: &'a [u8]) -> Result<Self::Emitter<'a>, Invalid> {
        Ok(PutUint::new(u64::from(*value)))
    }

    fn shifted(value: u8, _: usize) -> Result<u8, Invalid> {
        Ok(value)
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
            type Parser = Uint<$width, E, $ty>;
            type Emitter<'a> = PutUint<$width, E>;
            const EMPTY: $ty = 0;

            fn parser() -> Self::Parser {
                Uint::new()
            }

            fn emitter<'a>(value: &$ty, _: &'a [u8]) -> Result<Self::Emitter<'a>, Invalid> {
                Ok(PutUint::new(u64::from(*value)))
            }

            fn shifted(value: $ty, _: usize) -> Result<$ty, Invalid> {
                Ok(value)
            }
        }
    )*};
}
ints!(u16 = 2, u32 = 4, u64 = 8);

impl<const N: usize> Layout for [u8; N] {
    type Value = [u8; N];
    type Parser = Array<N>;
    type Emitter<'a> = PutArray<N>;
    const EMPTY: [u8; N] = [0; N];

    fn parser() -> Self::Parser {
        Array::new()
    }

    fn emitter<'a>(value: &[u8; N], _: &'a [u8]) -> Result<Self::Emitter<'a>, Invalid> {
        Ok(PutArray::new(*value))
    }

    fn shifted(value: [u8; N], _: usize) -> Result<[u8; N], Invalid> {
        Ok(value)
    }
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
}

impl<P: Layout> Parse for Counted<P>
where
    P::Value: Into<u64>,
{
    type Out<'a> = Span;

    #[inline]
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Option<Span>), Invalid> {
        const LONG: Invalid = Invalid("a message is too long to count");
        let mut used = 0;
        let left = match self.left {
            Some(left) => left,
            None => {
                let (count, found) = self.length.feed(input)?;
                used = count;
                self.head = self.head.checked_add(count).ok_or(LONG)?;
                let Some(length) = found else {
                    return Ok((used, None));
                };
                self.count = usize::try_from(length.into()).map_err(|_| LONG)?;
                self.count
            }
        };
        let take = left.min(input.len().saturating_sub(used));
        let used = used.saturating_add(take);
        let left = left.saturating_sub(take);
        if left != 0 {
            self.left = Some(left);
            return Ok((used, None));
        }
        let start = self.head;
        let end = start.checked_add(self.count).ok_or(LONG)?;
        self.head = 0;
        self.count = 0;
        self.left = None;
        Ok((used, Some(Span { start, end })))
    }

    fn end(&mut self) -> Result<(), Invalid> {
        if self.left.is_some() || self.head != 0 {
            Err(Invalid("the input ended inside counted bytes"))
        } else {
            self.length.end()
        }
    }
}

impl<P: Layout> Layout for Prefixed<P>
where
    P::Value: Into<u64> + TryFrom<u64>,
{
    type Value = Span;
    type Parser = Counted<P>;
    type Emitter<'a> = Seq<P::Emitter<'a>, PutBytes<'a>>;
    const EMPTY: Span = Span::EMPTY;

    fn parser() -> Self::Parser {
        Counted {
            length: P::parser(),
            head: 0,
            count: 0,
            left: None,
        }
    }

    fn emitter<'a>(value: &Span, bytes: &'a [u8]) -> Result<Self::Emitter<'a>, Invalid> {
        const LONG: Invalid = Invalid("bytes are too long for their length");
        let payload = value
            .of(bytes)
            .ok_or(Invalid("a span is outside its bytes"))?;
        let length = u64::try_from(payload.len()).map_err(|_| LONG)?;
        let length = P::Value::try_from(length).map_err(|_| LONG)?;
        Ok(Seq::new(
            P::emitter(&length, bytes)?,
            PutBytes::new(payload),
        ))
    }

    fn shifted(value: Span, by: usize) -> Result<Span, Invalid> {
        value.shifted(by)
    }
}

/// Declares a fixed layout. From a struct whose fields carry wire types it
/// writes the struct, its parser, its emitter, and under `cfg(kani)` a
/// harness named for the struct. From an enum with a tag type it writes a
/// tagged choice the same way. The [module](crate::layout) lists the wire
/// types. A layout has at least one field or choice, and each ends with a
/// comma.
#[macro_export]
macro_rules! layout {
    ($(#[$meta:meta])* $vis:vis struct $name:ident { $($body:tt)* }) => {
        $crate::layout!(@field [$(#[$meta])* $vis $name] [] $($body)*);
    };
    ($(#[$meta:meta])* $vis:vis enum $name:ident : $tag:ident be { $($body:tt)* }) => {
        $crate::layout!(@choice [$(#[$meta])* $vis $name]
            [$crate::layout::Int<$tag, $crate::parse::Be>] $($body)*);
    };
    ($(#[$meta:meta])* $vis:vis enum $name:ident : $tag:ident le { $($body:tt)* }) => {
        $crate::layout!(@choice [$(#[$meta])* $vis $name]
            [$crate::layout::Int<$tag, $crate::parse::Le>] $($body)*);
    };
    ($(#[$meta:meta])* $vis:vis enum $name:ident : $tag:ty { $($body:tt)* }) => {
        $crate::layout!(@choice [$(#[$meta])* $vis $name] [$tag] $($body)*);
    };

    // One field at a time: its wire type in `layout!`'s words becomes a type.
    (@field $head:tt [$($done:tt)*] $(#[$m:meta])* $field:ident : bytes(u8), $($rest:tt)*) => {
        $crate::layout!(@field $head [$($done)*
            { $(#[$m])* $field : $crate::layout::Prefixed<u8> }] $($rest)*);
    };
    (@field $head:tt [$($done:tt)*] $(#[$m:meta])* $field:ident : bytes($int:ident be), $($rest:tt)*) => {
        $crate::layout!(@field $head [$($done)*
            { $(#[$m])* $field : $crate::layout::Prefixed<$crate::layout::Int<$int, $crate::parse::Be>> }]
            $($rest)*);
    };
    (@field $head:tt [$($done:tt)*] $(#[$m:meta])* $field:ident : bytes($int:ident le), $($rest:tt)*) => {
        $crate::layout!(@field $head [$($done)*
            { $(#[$m])* $field : $crate::layout::Prefixed<$crate::layout::Int<$int, $crate::parse::Le>> }]
            $($rest)*);
    };
    (@field $head:tt [$($done:tt)*] $(#[$m:meta])* $field:ident : $int:ident be, $($rest:tt)*) => {
        $crate::layout!(@field $head [$($done)*
            { $(#[$m])* $field : $crate::layout::Int<$int, $crate::parse::Be> }] $($rest)*);
    };
    (@field $head:tt [$($done:tt)*] $(#[$m:meta])* $field:ident : $int:ident le, $($rest:tt)*) => {
        $crate::layout!(@field $head [$($done)*
            { $(#[$m])* $field : $crate::layout::Int<$int, $crate::parse::Le> }] $($rest)*);
    };
    (@field $head:tt [$($done:tt)*] $(#[$m:meta])* $field:ident : $wire:ty, $($rest:tt)*) => {
        $crate::layout!(@field $head [$($done)* { $(#[$m])* $field : $wire }] $($rest)*);
    };

    // Every field has its type: write the struct and its two machines.
    (@field [$(#[$meta:meta])* $vis:vis $name:ident]
        [$({ $(#[$m:meta])* $field:ident : $wire:ty })+]) => {
        $(#[$meta])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        $vis struct $name {
            $( $(#[$m])* pub $field: <$wire as $crate::layout::Layout>::Value, )*
        }

        const _: () = {
            use $crate::emit::Emit;
            use $crate::error::Invalid;
            use $crate::layout::Layout;
            use $crate::parse::Parse;

            // The place of each field, in order.
            #[allow(non_camel_case_types)]
            enum At { $($field,)* }

            struct Parts { $($field: <$wire as Layout>::Parser,)* }

            /// Reads one field after another. `at` is the field being
            /// read, `used` the bytes of the message read so far, and
            /// `base` where the field being read began.
            pub struct Parser {
                at: usize,
                used: usize,
                base: usize,
                value: $name,
                parts: Parts,
            }

            impl Parse for Parser {
                type Out<'a> = $name;

                #[inline]
                fn feed(&mut self, input: &[u8]) -> Result<(usize, Option<$name>), Invalid> {
                    let mut used = 0usize;
                    $(
                        if self.at == At::$field as usize {
                            let rest = match input.get(used..) {
                                Some(rest) => rest,
                                None => &[],
                            };
                            let (count, found) = self.parts.$field.feed(rest)?;
                            used = used.saturating_add(count);
                            self.used = self.used
                                .checked_add(count)
                                .ok_or(Invalid("a message is too long to count"))?;
                            let Some(found) = found else {
                                return Ok((used, None));
                            };
                            self.value.$field = <$wire as Layout>::shifted(found, self.base)?;
                            self.base = self.used;
                            self.at = self.at.saturating_add(1);
                        }
                    )*
                    self.at = 0;
                    self.used = 0;
                    self.base = 0;
                    Ok((used, Some(self.value)))
                }

                fn end(&mut self) -> Result<(), Invalid> {
                    if self.at != 0 {
                        return Err(Invalid("the input ended inside a message"));
                    }
                    $( self.parts.$field.end()?; )*
                    Ok(())
                }
            }

            struct Writers<'a> {
                $($field: <$wire as Layout>::Emitter<'a>,)*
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
                    )*
                    (written, true)
                }
            }

            impl Layout for $name {
                type Value = $name;
                type Parser = Parser;
                type Emitter<'a> = Emitter<'a>;
                const EMPTY: $name = $name { $($field: <$wire as Layout>::EMPTY,)* };

                fn parser() -> Parser {
                    Parser {
                        at: 0,
                        used: 0,
                        base: 0,
                        value: <$name as Layout>::EMPTY,
                        parts: Parts { $($field: <$wire as Layout>::parser(),)* },
                    }
                }

                fn emitter<'a>(value: &$name, bytes: &'a [u8]) -> Result<Emitter<'a>, Invalid> {
                    Ok(Emitter {
                        at: 0,
                        parts: Writers {
                            $($field: <$wire as Layout>::emitter(&value.$field, bytes)?,)*
                        },
                    })
                }

                fn shifted(value: $name, by: usize) -> Result<$name, Invalid> {
                    Ok($name { $($field: <$wire as Layout>::shifted(value.$field, by)?,)* })
                }
            }

            impl $crate::parse::Found for $name {
                fn last(&self) -> bool {
                    true
                }
            }

            #[cfg(kani)]
            impl kani::Arbitrary for Parser {
                fn any() -> Self {
                    Parser {
                        at: kani::any(),
                        used: kani::any(),
                        base: kani::any(),
                        value: kani::any(),
                        parts: Parts { $($field: kani::any(),)* },
                    }
                }
            }

            #[cfg(kani)]
            impl kani::Arbitrary for $name {
                fn any() -> Self {
                    $name { $($field: kani::any(),)* }
                }
            }
        };

        $crate::layout!(@harness $name);
    };

    // A tagged choice: the tag, then the layout the tag names.
    (@choice [$(#[$meta:meta])* $vis:vis $name:ident] [$tag:ty]
        $( $(#[$m:meta])* $choice:ident($wire:ty) = $value:literal, )+) => {
        $(#[$meta])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        $vis enum $name {
            $( $(#[$m])* $choice(<$wire as $crate::layout::Layout>::Value), )+
        }

        const _: () = {
            use $crate::emit::Emit;
            use $crate::error::Invalid;
            use $crate::layout::Layout;
            use $crate::parse::Parse;

            // The place of each choice, in order.
            enum At { $($choice,)+ }

            #[allow(non_snake_case)]
            struct Parts { $($choice: <$wire as Layout>::Parser,)+ }

            /// Reads the tag, then the choice it names. `at` is zero while
            /// the tag is read and then one more than the place of the
            /// choice. `base` is the length of the tag.
            pub struct Parser {
                at: usize,
                base: usize,
                tag: <$tag as Layout>::Parser,
                parts: Parts,
            }

            impl Parse for Parser {
                type Out<'a> = $name;

                #[inline]
                fn feed(&mut self, input: &[u8]) -> Result<(usize, Option<$name>), Invalid> {
                    const UNKNOWN: Invalid = Invalid("a tag names no choice");
                    let mut used = 0usize;
                    if self.at == 0 {
                        let (count, found) = self.tag.feed(input)?;
                        used = count;
                        self.base = self.base
                            .checked_add(count)
                            .ok_or(Invalid("a message is too long to count"))?;
                        let Some(tag) = found else {
                            return Ok((used, None));
                        };
                        self.at = match tag {
                            $( $value => (At::$choice as usize).saturating_add(1), )+
                            _ => return Err(UNKNOWN),
                        };
                    }
                    let rest = match input.get(used..) {
                        Some(rest) => rest,
                        None => &[],
                    };
                    $(
                        if self.at == (At::$choice as usize).saturating_add(1) {
                            let (count, found) = self.parts.$choice.feed(rest)?;
                            let used = used.saturating_add(count);
                            let Some(found) = found else {
                                return Ok((used, None));
                            };
                            let found = <$wire as Layout>::shifted(found, self.base)?;
                            self.at = 0;
                            self.base = 0;
                            return Ok((used, Some($name::$choice(found))));
                        }
                    )+
                    self.at = 0;
                    self.base = 0;
                    Err(UNKNOWN)
                }

                fn end(&mut self) -> Result<(), Invalid> {
                    if self.at != 0 || self.base != 0 {
                        return Err(Invalid("the input ended inside a message"));
                    }
                    self.tag.end()
                }
            }

            enum Writer<'a> { $($choice(<$wire as Layout>::Emitter<'a>),)+ }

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
                    };
                    (written.saturating_add(count), done)
                }
            }

            impl Layout for $name {
                type Value = $name;
                type Parser = Parser;
                type Emitter<'a> = Emitter<'a>;
                const EMPTY: $name = $crate::layout!(@empty $name $($choice($wire))+);

                fn parser() -> Parser {
                    Parser {
                        at: 0,
                        base: 0,
                        tag: <$tag as Layout>::parser(),
                        parts: Parts { $($choice: <$wire as Layout>::parser(),)+ },
                    }
                }

                fn emitter<'a>(value: &$name, bytes: &'a [u8]) -> Result<Emitter<'a>, Invalid> {
                    let (tag, choice) = match value {
                        $( $name::$choice(value) => (
                            $value,
                            Writer::$choice(<$wire as Layout>::emitter(value, bytes)?),
                        ), )+
                    };
                    Ok(Emitter {
                        tag: <$tag as Layout>::emitter(&tag, bytes)?,
                        tag_done: false,
                        choice,
                    })
                }

                fn shifted(value: $name, by: usize) -> Result<$name, Invalid> {
                    Ok(match value {
                        $( $name::$choice(value) => {
                            $name::$choice(<$wire as Layout>::shifted(value, by)?)
                        } )+
                    })
                }
            }

            impl $crate::parse::Found for $name {
                fn last(&self) -> bool {
                    true
                }
            }

            #[cfg(kani)]
            impl kani::Arbitrary for Parser {
                fn any() -> Self {
                    Parser {
                        at: kani::any(),
                        base: kani::any(),
                        tag: kani::any(),
                        parts: Parts { $($choice: kani::any(),)+ },
                    }
                }
            }

            #[cfg(kani)]
            impl kani::Arbitrary for $name {
                fn any() -> Self {
                    let place: usize = kani::any();
                    $(
                        if place == At::$choice as usize {
                            return $name::$choice(kani::any());
                        }
                    )+
                    <$name as Layout>::EMPTY
                }
            }
        };

        $crate::layout!(@harness $name);
    };

    (@empty $name:ident $first:ident($wire:ty) $($rest:tt)*) => {
        $name::$first(<$wire as $crate::layout::Layout>::EMPTY)
    };

    // The proof for one layout: from any state its parser can be in, any
    // one next byte and then the end of input do not panic. No loop over
    // one byte runs more than once, and the harness checks that.
    (@harness $name:ident) => {
        #[cfg(kani)]
        #[kani::proof]
        #[kani::unwind(3)]
        #[allow(non_snake_case)]
        fn $name() {
            use $crate::parse::Parse;
            let mut parser: <$name as $crate::layout::Layout>::Parser = kani::any();
            let byte: u8 = kani::any();
            let _ = parser.feed(&[byte]);
            let _ = parser.end();
        }
    };
}
