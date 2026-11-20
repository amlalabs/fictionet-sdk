//! A fixed-size struct layout, read from its gathered octets.
//!
//! [`layout_fixed!`](crate::layout_fixed) writes, for a struct whose fields
//! all have a fixed size, only what is its own: where each field sits, how
//! its octets become the struct and back ([`Fixed::decode`],
//! [`Fixed::encode`]), and its rules ([`Fixed::rule`]). The parser is
//! [`Gathered`] for every such struct: it gathers the struct's octets, and
//! each time it has some it reads them as `Layout::read` does, so a struct
//! has one read path. A rule is checked as soon as its field's octets are
//! all there.
use crate::error::Flaw;
use crate::layout::Int;
use crate::parse::{Be, Bytewise, Fed, Parse, pull, rest};
use crate::view::{Name, Place, View};
use fictionet_core::{SM, Source, Time};

/// A wire type of a fixed size: its width, and its value read from and
/// written to octets at a place. `layout_fixed!` uses it.
#[doc(hidden)]
pub trait FixedWire {
    type Value: Copy;
    const WIDTH: usize;
    /// The value at `at`. `held` holds at least `at + WIDTH` octets.
    fn get(held: &[u8], at: usize) -> Self::Value;
    /// Writes `value` at `at`. `out` holds at least `at + WIDTH` octets.
    fn put(value: &Self::Value, out: &mut [u8], at: usize);
}

impl FixedWire for u8 {
    type Value = Self;
    const WIDTH: usize = 1;

    #[inline]
    fn get(held: &[u8], at: usize) -> Self {
        held[at]
    }

    #[inline]
    fn put(value: &Self, out: &mut [u8], at: usize) {
        out[at] = *value;
    }
}

impl FixedWire for Int<u16, Be> {
    type Value = u16;
    const WIDTH: usize = 2;

    #[inline]
    fn get(held: &[u8], at: usize) -> u16 {
        (u16::from(held[at]) << 8) | u16::from(held[at + 1])
    }

    #[inline]
    fn put(value: &u16, out: &mut [u8], at: usize) {
        out[at] = (*value >> 8) as u8;
        out[at + 1] = *value as u8;
    }
}

impl FixedWire for Int<u32, Be> {
    type Value = u32;
    const WIDTH: usize = 4;

    #[inline]
    fn get(held: &[u8], at: usize) -> u32 {
        (u32::from(held[at]) << 24)
            | (u32::from(held[at + 1]) << 16)
            | (u32::from(held[at + 2]) << 8)
            | u32::from(held[at + 3])
    }

    #[inline]
    fn put(value: &u32, out: &mut [u8], at: usize) {
        out[at] = (*value >> 24) as u8;
        out[at + 1] = (*value >> 16) as u8;
        out[at + 2] = (*value >> 8) as u8;
        out[at + 3] = *value as u8;
    }
}

impl<const N: usize> FixedWire for [u8; N] {
    type Value = [u8; N];
    const WIDTH: usize = N;

    #[inline]
    fn get(held: &[u8], at: usize) -> [u8; N] {
        let mut value = [0; N];
        value.copy_from_slice(&held[at..at + N]);
        value
    }

    #[inline]
    fn put(value: &[u8; N], out: &mut [u8], at: usize) {
        out[at..at + N].copy_from_slice(value);
    }
}

/// What the parser and `Layout::read` need of a fixed-size struct.
/// `layout_fixed!` implements it.
#[doc(hidden)]
pub trait Fixed: Sized + Copy {
    type Error: From<Flaw>;
    /// The struct's octets.
    const SIZE: usize;
    /// The struct's name, as an output shows it.
    const NAME: &'static str;

    /// The struct from its octets. `held` holds at least `SIZE` octets;
    /// those past the ones read so far are zero.
    fn decode(held: &[u8]) -> Self;

    /// Writes the struct's octets. `out` holds at least `SIZE` octets.
    fn encode(value: &Self, out: &mut [u8]);

    /// The first rule that fails among the fields whose octets lie within
    /// the first `have`, in field order, and where that field ends. A
    /// field's rules see only that field and the fields before it.
    ///
    /// # Errors
    ///
    /// The rule's refusal, and the end of its field.
    fn rule(value: &Self, have: usize) -> Result<(), (Self::Error, usize)>;

    /// Shows the struct as `Layout::show` does.
    fn show<V: View>(value: &Self, name: Name, at: usize, bytes: &[u8], output: &mut V);
}

/// The struct at the start of `bytes`, read as its parser reads it from its
/// start, or `None` when its octets are not all there or a rule fails.
#[inline]
#[must_use]
pub fn fixed_read<F: Fixed>(bytes: &[u8]) -> Option<(F, usize)> {
    if bytes.len() < F::SIZE {
        return None;
    }
    let value = F::decode(bytes);
    match F::rule(&value, F::SIZE) {
        Ok(()) => Some((value, F::SIZE)),
        Err(_) => None,
    }
}

/// The struct's octets, once every rule holds.
///
/// # Errors
///
/// The first rule's refusal.
#[inline]
pub fn fixed_bytes<F: Fixed, const N: usize>(value: &F) -> Result<[u8; N], F::Error> {
    if let Err((error, _)) = F::rule(value, N) {
        return Err(error);
    }
    let mut out = [0; N];
    F::encode(value, &mut out);
    Ok(out)
}

/// The parser of every fixed-size struct: gathers its `N` octets, and reads
/// them each time it has more.
#[doc(hidden)]
pub struct Gathered<F: Fixed, const N: usize> {
    held: [u8; N],
    have: usize,
    given: bool,
    out: Option<Result<Fed<F>, F::Error>>,
}

impl<F: Fixed, const N: usize> Gathered<F, N> {
    /// A parser at the start of the struct.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            held: [0; N],
            have: 0,
            given: false,
            out: None,
        }
    }

    /// The parser holds the first `reached` octets, `before` of them from
    /// earlier. The first rule that fails among the fields they cover ends
    /// the struct where that field ends, and the octets are dropped; once
    /// all `N` are there and every rule holds, the struct. Gives the count
    /// of octets taken since `before`.
    ///
    /// Taking octets one at a time and taking them all at once leave the
    /// same state: a rule sees only its own field and those before it, so
    /// the first rule to fail is the one whose field the octets complete
    /// first.
    #[inline]
    fn settle(&mut self, reached: usize, before: usize) -> usize {
        let value = F::decode(&self.held);
        match F::rule(&value, reached) {
            Err((error, end)) => {
                self.held = [0; N];
                self.have = end;
                self.given = true;
                self.out = Some(Err(error));
            }
            Ok(()) => {
                self.have = reached;
                if reached >= N {
                    self.given = true;
                    self.out = Some(Ok(Fed::Last(value)));
                }
            }
        }
        self.have.saturating_sub(before)
    }
}

impl<F: Fixed, const N: usize> Default for Gathered<F, N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<F: Fixed, const N: usize> Bytewise for Gathered<F, N> {
    fn full(&self) -> bool {
        self.given || self.have >= N
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        let before = self.have;
        self.held[before] = byte;
        self.settle(before + 1, before);
    }

    #[inline]
    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full() {
            return 0;
        }
        let before = self.have;
        let room = N - before;
        let take = if bytes.len() < room {
            bytes.len()
        } else {
            room
        };
        if take == 0 {
            return 0;
        }
        let reached = before + take;
        self.held[before..reached].copy_from_slice(&bytes[..take]);
        self.settle(reached, before)
    }
}

impl<F: Fixed, const N: usize> SM<u8> for Gathered<F, N> {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        pull(self, now, inputs)
    }
}

impl<F: Fixed, const N: usize> Source<Result<Fed<F>, F::Error>> for Gathered<F, N> {
    fn next(&mut self) -> Option<Result<Fed<F>, F::Error>> {
        self.out.take()
    }
}

impl<F: Fixed, const N: usize> Parse for Gathered<F, N> {
    type Out = F;
    type Error = <F as Fixed>::Error;

    fn end(&mut self) -> Result<(), <F as Fixed>::Error> {
        if self.given || self.have == 0 {
            return Ok(());
        }
        Err(Flaw::Cut.into())
    }

    fn reset(&mut self) {
        self.held = [0; N];
        self.have = 0;
        self.given = false;
        self.out = None;
    }

    fn show<V: View>(&self, found: &F, place: Place<'_>, output: &mut V) {
        F::show(
            found,
            Name::Is(F::NAME),
            place.fed,
            rest(place.input, place.fed),
            output,
        );
    }
}

/// Declares a fixed-size struct layout in [`layout!`](crate::layout)'s words.
///
/// It writes the same struct and `Layout`. What it writes is the struct's own part, [`Fixed`]:
/// where each field sits and its rules. Its parser is [`Gathered`] and its
/// emitter `PutArray`, the same for every such struct.
#[macro_export]
macro_rules! layout_fixed {
    ($(#[$meta:meta])* $vis:vis struct $name:ident { $($body:tt)* }) => {
        $crate::layout_fixed!(@fields [[$(#[$meta])*] $vis $name [$crate::error::Flaw]] []
            [0usize] $($body)*);
    };
    ($(#[$meta:meta])* $vis:vis struct $name:ident else $error:ty { $($body:tt)* }) => {
        $crate::layout_fixed!(@fields [[$(#[$meta])*] $vis $name [$error]] [] [0usize] $($body)*);
    };

    // One field at a time: its wire type, where it starts, its rules.
    (@fields $head:tt [$($done:tt)*] [$at:expr] $(#[$m:meta])* $field:ident : $int:ident be
        $(where $rule:tt)* , $($rest:tt)*) => {
        $crate::layout_fixed!(@fields $head
            [$($done)* { [$(#[$m])*] $field [$crate::layout::Int<$int, $crate::parse::Be>] [$at]
                [$($rule)*] }]
            [$at + <$crate::layout::Int<$int, $crate::parse::Be> as $crate::fixed::FixedWire>::WIDTH]
            $($rest)*);
    };
    (@fields $head:tt [$($done:tt)*] [$at:expr] $(#[$m:meta])* $field:ident : $wire:ty
        $(where $rule:tt)* , $($rest:tt)*) => {
        $crate::layout_fixed!(@fields $head
            [$($done)* { [$(#[$m])*] $field [$wire] [$at] [$($rule)*] }]
            [$at + <$wire as $crate::fixed::FixedWire>::WIDTH] $($rest)*);
    };
    (@fields $head:tt $done:tt [$at:expr]) => {
        $crate::layout_fixed!(@build $head $done [$at]);
    };

    (@build [[$(#[$meta:meta])*] $vis:vis $name:ident [$error:ty]]
        [$({ [$(#[$m:meta])*] $field:ident [$wire:ty] [$at:expr] [$($rule:tt)*] })+]
        [$size:expr]) => {
        $(#[$meta])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        $vis struct $name {
            $( $(#[$m])* pub $field: <$wire as $crate::fixed::FixedWire>::Value, )+
        }

        #[allow(non_upper_case_globals, non_local_definitions)]
        impl $name { const CODEC: () = {
            use $crate::fixed::FixedWire;
            use $crate::layout::Layout;

            const SIZE: usize = $size;

            impl $crate::fixed::Fixed for $name {
                type Error = $error;
                const SIZE: usize = SIZE;
                const NAME: &'static str = stringify!($name);

                #[inline]
                fn decode(held: &[u8]) -> $name {
                    let held = &held[..SIZE];
                    $name { $( $field: <$wire as FixedWire>::get(held, $at), )+ }
                }

                #[inline]
                fn encode(value: &$name, out: &mut [u8]) {
                    let out = &mut out[..SIZE];
                    $( <$wire as FixedWire>::put(&value.$field, out, $at); )+
                }

                #[allow(unused_variables)]
                #[inline]
                fn rule(value: &$name, have: usize) -> Result<(), ($error, usize)> {
                    // Each field's rules see that field and the ones before it.
                    $(
                        let $field = value.$field;
                        $crate::layout_fixed!(@rules have [$($rule)*]
                            [$at + <$wire as FixedWire>::WIDTH]);
                    )+
                    Ok(())
                }

                fn show<V: $crate::view::View>(value: &$name, name: $crate::view::Name, at: usize,
                    bytes: &[u8], output: &mut V) {
                    output.open(name, $crate::layout::span_at(at, SIZE));
                    $( <$wire as Layout<'static>>::show(&value.$field,
                        $crate::view::Name::Is(stringify!($field)), at.saturating_add($at), bytes,
                        output); )+
                    output.close();
                }
            }

            impl<'a> Layout<'a> for $name {
                type Value = $name;
                type Error = $error;
                type Parser = $crate::fixed::Gathered<$name, SIZE>;
                type Emitter = $crate::emit::PutArray<SIZE>;
                const EMPTY: $name = $name {
                    $( $field: <$wire as Layout<'static>>::EMPTY, )+
                };

                fn parser() -> Self::Parser {
                    $crate::fixed::Gathered::new()
                }

                fn emitter(value: &$name, _: &'a [u8]) -> Result<Self::Emitter, $error> {
                    match $crate::fixed::fixed_bytes::<$name, SIZE>(value) {
                        Ok(bytes) => Ok($crate::emit::PutArray::new(bytes)),
                        Err(error) => Err(error),
                    }
                }

                fn size(_: &$name) -> usize {
                    SIZE
                }

                fn shifted(value: $name, _: usize) -> Result<$name, $crate::error::Flaw> {
                    Ok(value)
                }

                fn show<V: $crate::view::View>(value: &$name, name: $crate::view::Name, at: usize,
                    bytes: &[u8], output: &mut V) {
                    <$name as $crate::fixed::Fixed>::show(value, name, at, bytes, output);
                }

                #[inline]
                fn read(bytes: &[u8]) -> Option<($name, usize)> {
                    $crate::fixed::fixed_read(bytes)
                }
            }
        }; }
    };

    // Each rule of a field, checked once its octets, the first `$end`, are
    // there: a pattern its value matches, or a condition that holds.
    (@rules $have:ident [$($rule:tt)*] [$end:expr]) => {
        $( $crate::layout_fixed!(@rule $have $rule [$end]); )*
    };
    (@rule $have:ident { $holds:expr, else $refusal:expr } [$end:expr]) => {
        if $have >= $end {
            if !($holds) {
                return Err(($refusal, $end));
            }
        }
    };
}
