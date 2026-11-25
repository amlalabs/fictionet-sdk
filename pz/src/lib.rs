//! Provable zerocopy: wire structs read and written at fixed offsets in safe
//! Rust, used as with zerocopy.
//!
//! `#[derive(FromBytes, IntoBytes)]` on a `#[repr(C)]` struct of `u8`,
//! `[u8; K]`, [`U16`](byteorder::U16), [`U32`](byteorder::U32),
//! [`U64`](byteorder::U64) and other derived structs writes, for the
//! struct, a pure `pz_read(&[u8; N]) -> Self` and `pz_write(&self) -> [u8; N]`
//! with every offset a literal, and the trait methods around them. The only
//! length check on the read side is [`split`]; on the write side it is the
//! one in `write_to_prefix`. There are no pointer casts and no unsafe code,
//! so Aeneas translates every body, and the Lean theorems the derive's
//! writer (`fictionet-pz-layout`) emits are about that translation.
//!
//! Attributes:
//! - `#[pz(bits(a: 4, b: 12))]` on a `U16`, `U32` or `U64` field: a getter
//!   and a setter per bit field, numbered from the most significant bit.
//!   When every bit field of the word lies inside one octet (`4, 4, 8` in
//!   16 bits), each getter reads its octet: no byte swap of the whole word.
//! - `#[pz(size = N)]` on a field whose type is another derived struct of
//!   `N` octets. Its type must be named from the crate root or from the
//!   module the outer struct is in.
//! - `#[pz(check(>= 8, else Error::Length))]` on a `u8`, `U16`, `U32` or
//!   `U64` field, with `#[pz(error = Error, short = Error::Short)]` on the
//!   struct: `validate` and `parse` (the read, then the checks in field
//!   order).
#![no_std]
#![forbid(unsafe_code)]
#![allow(
    clippy::inline_always,
    reason = "the reads and writes must inline into the caller as zerocopy's do: the benches compare them"
)]
#![allow(
    clippy::type_complexity,
    reason = "zerocopy's signature for ref_from_prefix, kept so callers read the same"
)]

use core::marker::PhantomData;

pub use fictionet_pz_derive::{Choice, FromBytes, Immutable, IntoBytes, KnownLayout, Unaligned};

/// The source or destination is shorter than the type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SizeError;

/// The first `N` octets of `source` as an array, and the rest; `None` when
/// `source` is shorter than `N`. The one length check on the read side.
#[cfg_attr(not(feature = "small"), inline(always))]
#[must_use]
pub fn split<const N: usize>(source: &[u8]) -> Option<(&[u8; N], &[u8])> {
    if source.len() < N {
        return None;
    }
    let (head, rest) = source.split_at(N);
    let Ok(head) = <&[u8; N]>::try_from(head) else {
        return None;
    };
    Some((head, rest))
}

/// The first `count` octets of `source` and the rest; `None` when `source`
/// is shorter. The length check of a variable-size part: a field counted by
/// a length read before it, or the data after a header.
#[cfg_attr(not(feature = "small"), inline(always))]
#[must_use]
pub const fn take(source: &[u8], count: usize) -> Option<(&[u8], &[u8])> {
    if source.len() < count {
        return None;
    }
    Some(source.split_at(count))
}

/// A value read from the front of a byte slice, and the octets after it.
///
/// Every variable-size part plugs in here: a record read with
/// [`take_prefixed`] or [`cover`], a list item, a [`Choice`], and the leaf
/// readers (a `VarInt`, an ASN.1 `INTEGER`, a literal). A value may borrow
/// the octets it came from (`&'a [u8]`), so nothing is copied up front.
pub trait Read<'a>: Sized {
    /// Why the octets are not a value.
    type Error;
    /// The value at the front of `source`, and the rest.
    ///
    /// # Errors
    ///
    /// When the front of `source` is not a value.
    fn read(source: &'a [u8]) -> Result<(Self, &'a [u8]), Self::Error>;
}

/// A length field of `N` octets: the number of octets it counts.
pub trait Length<const N: usize>: FromWire<N> {
    /// The octets counted.
    fn count(&self) -> usize;
}

/// The value after a length field of type `L` (`N` octets), as the octets
/// it counts, and the rest; `None` when `source` is shorter than the field
/// or than the count. The value borrows `source`.
#[cfg_attr(not(feature = "small"), inline(always))]
#[must_use]
pub fn take_prefixed<const N: usize, L: Length<N>>(source: &[u8]) -> Option<(&[u8], &[u8])> {
    let Some((head, rest)) = split::<N>(source) else {
        return None;
    };
    take(rest, L::from_wire(*head).count())
}

/// The value `T` reads from exactly the next `count` octets, and the rest.
///
/// A record length covering its body. `short` when fewer than `count`
/// octets are left; `extra` when `T` leaves some of the `count` unread;
/// else `T`'s own error.
///
/// # Errors
///
/// `short`, `extra`, or `T`'s error.
#[cfg_attr(not(feature = "small"), inline(always))]
pub fn cover<'a, T: Read<'a>>(
    source: &'a [u8],
    count: usize,
    short: T::Error,
    extra: T::Error,
) -> Result<(T, &'a [u8]), T::Error> {
    let Some((inner, rest)) = take(source, count) else {
        return Err(short);
    };
    match T::read(inner) {
        Ok((value, left)) => {
            if left.is_empty() {
                Ok((value, rest))
            } else {
                Err(extra)
            }
        }
        Err(e) => Err(e),
    }
}

/// Every octet left, as one value: the body of a [`cover`] that has no
/// inner structure. It never fails; `E` is the error of the reader it is
/// part of.
pub struct All<'a, E> {
    /// The octets.
    pub octets: &'a [u8],
    error: PhantomData<E>,
}

impl<'a, E> Read<'a> for All<'a, E> {
    type Error = E;
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn read(source: &'a [u8]) -> Result<(Self, &'a [u8]), E> {
        let (octets, rest) = source.split_at(source.len());
        Ok((
            Self {
                octets,
                error: PhantomData,
            },
            rest,
        ))
    }
}

/// The items of a list, read one at a time in place: no allocation and no
/// copy up front. Each item is `T` at the front of the octets left; the
/// list ends when none are left. After an error the list ends.
///
/// Ordinary code iterates it with `for`. Translated code drives it with
/// `while let Some(item) = items.next()`, as [`count`] does: adaptors and
/// closures go through library code that Aeneas leaves as axioms.
pub struct Items<'a, T> {
    rest: &'a [u8],
    item: PhantomData<T>,
}

impl<'a, T> Items<'a, T> {
    /// The items of the list held in `octets`.
    #[cfg_attr(not(feature = "small"), inline(always))]
    #[must_use]
    pub const fn new(octets: &'a [u8]) -> Self {
        Self {
            rest: octets,
            item: PhantomData,
        }
    }
    /// The octets not read yet.
    #[cfg_attr(not(feature = "small"), inline(always))]
    #[must_use]
    pub const fn rest(&self) -> &'a [u8] {
        self.rest
    }
}

impl<'a, T: Read<'a>> Iterator for Items<'a, T> {
    type Item = Result<T, T::Error>;
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn next(&mut self) -> Option<Result<T, T::Error>> {
        let rest = self.rest;
        if rest.is_empty() {
            return None;
        }
        match T::read(rest) {
            Ok((value, after)) => {
                self.rest = after;
                Some(Ok(value))
            }
            Err(e) => {
                let (_, none) = rest.split_at(rest.len());
                self.rest = none;
                Some(Err(e))
            }
        }
    }
}

/// The number of items in the list held in `octets`, every one read in
/// order; or the first item's error.
///
/// # Errors
///
/// The error of the first item that is not a `T`.
#[cfg_attr(not(feature = "small"), inline(always))]
#[allow(
    clippy::while_let_on_iterator,
    reason = "a for loop goes through IntoIterator, which Aeneas leaves as an axiom"
)]
pub fn count<'a, T: Read<'a>>(octets: &'a [u8]) -> Result<usize, T::Error> {
    let mut items = Items::<T>::new(octets);
    let mut n: usize = 0;
    while let Some(item) = items.next() {
        match item {
            Ok(_) => n = n.wrapping_add(1),
            Err(e) => return Err(e),
        }
    }
    Ok(n)
}

/// An enum read as a tag of `N` octets, then the reader of the tag's arm.
/// `#[derive(Choice)]` writes it, and the [`Read`] impl that calls
/// [`choose`].
pub trait Choice<'a, const N: usize>: Sized {
    /// The tag's type.
    type Tag: FromWire<N>;
    /// Why the octets are not a value.
    type Error;
    /// The error when the tag is cut short.
    fn short() -> Self::Error;
    /// The arm `tag` selects, read from `rest`, and the octets after it;
    /// the declared error for an unknown tag.
    ///
    /// # Errors
    ///
    /// The declared error, or the arm's.
    fn arm(tag: Self::Tag, rest: &'a [u8]) -> Result<(Self, &'a [u8]), Self::Error>;
}

/// The tag at the front of `source`, then the arm it selects.
///
/// # Errors
///
/// [`Choice::short`] when `source` is shorter than the tag, else the arm's.
#[cfg_attr(not(feature = "small"), inline(always))]
pub fn choose<'a, const N: usize, C: Choice<'a, N>>(
    source: &'a [u8],
) -> Result<(C, &'a [u8]), C::Error> {
    let Some((head, rest)) = split::<N>(source) else {
        return Err(C::short());
    };
    C::arm(C::Tag::from_wire(*head), rest)
}

impl FromWire<1> for u8 {
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn from_wire(octets: [u8; 1]) -> Self {
        octets[0]
    }
}

impl Length<1> for u8 {
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn count(&self) -> usize {
        usize::from(*self)
    }
}

impl Length<2> for byteorder::U16 {
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn count(&self) -> usize {
        usize::from(self.get())
    }
}

impl Length<3> for byteorder::U24 {
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn count(&self) -> usize {
        self.get() as usize
    }
}

impl Length<4> for byteorder::U32 {
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn count(&self) -> usize {
        self.get() as usize
    }
}

/// A value read from exactly `N` octets.
///
/// The derives use it for every field
/// that is not a `u8` or a `[u8; K]`, so a field's type must be one whose
/// octet count is `N`: a type that only shares a name with `U16` does not
/// compile.
pub trait FromWire<const N: usize>: Sized {
    /// The value the `N` octets give.
    fn from_wire(octets: [u8; N]) -> Self;
}

/// A value written as exactly `N` octets.
pub trait IntoWire<const N: usize> {
    /// The value's `N` octets.
    fn to_wire(&self) -> [u8; N];
}

/// Types that can be read from the front of a byte slice.
pub trait FromBytes: Sized {
    /// Size of the type in octets.
    const SIZE: usize;
    /// Copies `Self` out of the first `SIZE` octets; returns the rest.
    ///
    /// # Errors
    ///
    /// [`SizeError`] when `source` is shorter than `SIZE`.
    fn read_from_prefix(source: &[u8]) -> Result<(Self, &[u8]), SizeError>;
    /// Like zerocopy's `ref_from_prefix`, but the [`Ref`] holds a copy.
    ///
    /// # Errors
    ///
    /// [`SizeError`] when `source` is shorter than `SIZE`.
    fn ref_from_prefix(source: &[u8]) -> Result<(Ref<&[u8], Self>, &[u8]), SizeError>;
}

/// Types that can be written to the front of a byte slice.
pub trait IntoBytes {
    /// `[u8; SIZE]`.
    type Bytes;
    /// The octets of `self`, by value (zerocopy returns `&[u8]`).
    fn as_bytes(&self) -> Self::Bytes;
    /// Writes `self` into the first `SIZE` octets of `dst`.
    ///
    /// # Errors
    ///
    /// [`SizeError`] when `dst` is shorter than `SIZE`; `dst` is unchanged.
    fn write_to_prefix(&self, dst: &mut [u8]) -> Result<(), SizeError>;
}

/// Marker trait, kept so that code written for zerocopy derives the same set.
pub trait KnownLayout {}
/// Marker trait, kept so that code written for zerocopy derives the same set.
pub trait Immutable {}
/// Marker trait, kept so that code written for zerocopy derives the same set.
pub trait Unaligned {}

/// A typed view of the front of a byte slice, used like `zerocopy::Ref`.
/// It holds a copy of `T`; the byte swaps stay lazy, since `U16` is its
/// octets.
pub struct Ref<B, T> {
    value: T,
    bytes: B,
}

impl<'a, T> Ref<&'a [u8], T> {
    /// Used by the derive. `bytes` is the checked prefix `value` was read from.
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub const fn from_parts(value: T, bytes: &'a [u8]) -> Self {
        Ref { value, bytes }
    }
    /// The octets behind this view.
    #[cfg_attr(not(feature = "small"), inline(always))]
    #[must_use]
    pub const fn bytes(r: &Self) -> &'a [u8] {
        r.bytes
    }
}

impl<'a, T: FromBytes> Ref<&'a [u8], T> {
    /// The view of the first `T::SIZE` octets of `source`, and the rest.
    ///
    /// # Errors
    ///
    /// [`SizeError`] when `source` is shorter than `T::SIZE`.
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn from_prefix(source: &'a [u8]) -> Result<(Self, &'a [u8]), SizeError> {
        T::ref_from_prefix(source)
    }
}

impl<B, T> core::ops::Deref for Ref<B, T> {
    type Target = T;
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn deref(&self) -> &T {
        &self.value
    }
}

/// Big-endian unsigned integers stored as their octets, as in zerocopy.
pub mod byteorder {
    use crate::{FromWire, IntoWire};

    /// A big-endian `u16` stored as its two octets.
    #[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
    #[repr(transparent)]
    pub struct U16(pub [u8; 2]);
    /// A big-endian `u32` stored as its four octets.
    #[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
    #[repr(transparent)]
    pub struct U32(pub [u8; 4]);
    /// A big-endian `u64` stored as its eight octets.
    #[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
    #[repr(transparent)]
    pub struct U64(pub [u8; 8]);
    /// A big-endian 24-bit number stored as its three octets: a TLS
    /// handshake length.
    #[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
    #[repr(transparent)]
    pub struct U24(pub [u8; 3]);

    impl U24 {
        /// The low 24 bits of `n` in network order.
        #[cfg_attr(not(feature = "small"), inline(always))]
        #[must_use]
        pub const fn new(n: u32) -> Self {
            let b = n.to_be_bytes();
            Self([b[1], b[2], b[3]])
        }
        /// The number the three octets give.
        #[cfg_attr(not(feature = "small"), inline(always))]
        #[must_use]
        pub const fn get(self) -> u32 {
            u32::from_be_bytes([0, self.0[0], self.0[1], self.0[2]])
        }
    }
    impl FromWire<3> for U24 {
        #[cfg_attr(not(feature = "small"), inline(always))]
        fn from_wire(octets: [u8; 3]) -> Self {
            Self(octets)
        }
    }
    impl IntoWire<3> for U24 {
        #[cfg_attr(not(feature = "small"), inline(always))]
        fn to_wire(&self) -> [u8; 3] {
            self.0
        }
    }

    impl U16 {
        /// `n` in network order.
        #[cfg_attr(not(feature = "small"), inline(always))]
        #[must_use]
        pub const fn new(n: u16) -> Self {
            Self(n.to_be_bytes())
        }
        /// The number the two octets give.
        #[cfg_attr(not(feature = "small"), inline(always))]
        #[must_use]
        pub const fn get(self) -> u16 {
            u16::from_be_bytes(self.0)
        }
        /// Stores `n` in network order.
        #[cfg_attr(not(feature = "small"), inline(always))]
        pub const fn set(&mut self, n: u16) {
            self.0 = n.to_be_bytes();
        }
    }
    impl U32 {
        /// `n` in network order.
        #[cfg_attr(not(feature = "small"), inline(always))]
        #[must_use]
        pub const fn new(n: u32) -> Self {
            Self(n.to_be_bytes())
        }
        /// The number the four octets give.
        #[cfg_attr(not(feature = "small"), inline(always))]
        #[must_use]
        pub const fn get(self) -> u32 {
            u32::from_be_bytes(self.0)
        }
        /// Stores `n` in network order.
        #[cfg_attr(not(feature = "small"), inline(always))]
        pub const fn set(&mut self, n: u32) {
            self.0 = n.to_be_bytes();
        }
    }
    impl U64 {
        /// `n` in network order.
        #[cfg_attr(not(feature = "small"), inline(always))]
        #[must_use]
        pub const fn new(n: u64) -> Self {
            Self(n.to_be_bytes())
        }
        /// The number the eight octets give.
        #[cfg_attr(not(feature = "small"), inline(always))]
        #[must_use]
        pub const fn get(self) -> u64 {
            u64::from_be_bytes(self.0)
        }
        /// Stores `n` in network order.
        #[cfg_attr(not(feature = "small"), inline(always))]
        pub const fn set(&mut self, n: u64) {
            self.0 = n.to_be_bytes();
        }
    }

    impl U16 {
        /// Bits `shift..shift + w` of octet `index`, where `mask` is
        /// `2^w - 1` and `shift + w <= 8`; octet 0 is the first on the wire,
        /// the most significant. A bit field inside one octet is read from
        /// that octet: no byte swap of the whole number.
        #[cfg_attr(not(feature = "small"), inline(always))]
        #[must_use]
        pub const fn octet_bits(self, index: usize, shift: u32, mask: u8) -> u8 {
            (self.0[index] >> shift) & mask
        }
        /// Bits `shift..shift + w` of the number, counted from the least
        /// significant bit, where `mask` is `2^w - 1`.
        #[cfg_attr(not(feature = "small"), inline(always))]
        #[must_use]
        pub const fn bits(self, shift: u32, mask: u16) -> u16 {
            (self.get() >> shift) & mask
        }
        /// Sets bits `shift..shift + w` from the low `w` bits of `v`, where
        /// `mask` is `2^w - 1`; every other bit stays.
        #[cfg_attr(not(feature = "small"), inline(always))]
        pub const fn set_bits(&mut self, shift: u32, mask: u16, v: u16) {
            self.set((self.get() & !(mask << shift)) | ((v & mask) << shift));
        }
    }
    impl U32 {
        /// Bits `shift..shift + w` of octet `index`, where `mask` is
        /// `2^w - 1` and `shift + w <= 8`; octet 0 is the first on the wire,
        /// the most significant. A bit field inside one octet is read from
        /// that octet: no byte swap of the whole number.
        #[cfg_attr(not(feature = "small"), inline(always))]
        #[must_use]
        pub const fn octet_bits(self, index: usize, shift: u32, mask: u8) -> u8 {
            (self.0[index] >> shift) & mask
        }
        /// Bits `shift..shift + w` of the number, counted from the least
        /// significant bit, where `mask` is `2^w - 1`.
        #[cfg_attr(not(feature = "small"), inline(always))]
        #[must_use]
        pub const fn bits(self, shift: u32, mask: u32) -> u32 {
            (self.get() >> shift) & mask
        }
        /// Sets bits `shift..shift + w` from the low `w` bits of `v`, where
        /// `mask` is `2^w - 1`; every other bit stays.
        #[cfg_attr(not(feature = "small"), inline(always))]
        pub const fn set_bits(&mut self, shift: u32, mask: u32, v: u32) {
            self.set((self.get() & !(mask << shift)) | ((v & mask) << shift));
        }
    }
    impl U64 {
        /// Bits `shift..shift + w` of octet `index`, where `mask` is
        /// `2^w - 1` and `shift + w <= 8`; octet 0 is the first on the wire,
        /// the most significant. A bit field inside one octet is read from
        /// that octet: no byte swap of the whole number.
        #[cfg_attr(not(feature = "small"), inline(always))]
        #[must_use]
        pub const fn octet_bits(self, index: usize, shift: u32, mask: u8) -> u8 {
            (self.0[index] >> shift) & mask
        }
        /// Bits `shift..shift + w` of the number, counted from the least
        /// significant bit, where `mask` is `2^w - 1`.
        #[cfg_attr(not(feature = "small"), inline(always))]
        #[must_use]
        pub const fn bits(self, shift: u32, mask: u64) -> u64 {
            (self.get() >> shift) & mask
        }
        /// Sets bits `shift..shift + w` from the low `w` bits of `v`, where
        /// `mask` is `2^w - 1`; every other bit stays.
        #[cfg_attr(not(feature = "small"), inline(always))]
        pub const fn set_bits(&mut self, shift: u32, mask: u64, v: u64) {
            self.set((self.get() & !(mask << shift)) | ((v & mask) << shift));
        }
    }
    impl FromWire<2> for U16 {
        #[cfg_attr(not(feature = "small"), inline(always))]
        fn from_wire(octets: [u8; 2]) -> Self {
            Self(octets)
        }
    }
    impl IntoWire<2> for U16 {
        #[cfg_attr(not(feature = "small"), inline(always))]
        fn to_wire(&self) -> [u8; 2] {
            self.0
        }
    }
    impl FromWire<4> for U32 {
        #[cfg_attr(not(feature = "small"), inline(always))]
        fn from_wire(octets: [u8; 4]) -> Self {
            Self(octets)
        }
    }
    impl IntoWire<4> for U32 {
        #[cfg_attr(not(feature = "small"), inline(always))]
        fn to_wire(&self) -> [u8; 4] {
            self.0
        }
    }
    impl FromWire<8> for U64 {
        #[cfg_attr(not(feature = "small"), inline(always))]
        fn from_wire(octets: [u8; 8]) -> Self {
            Self(octets)
        }
    }
    impl IntoWire<8> for U64 {
        #[cfg_attr(not(feature = "small"), inline(always))]
        fn to_wire(&self) -> [u8; 8] {
            self.0
        }
    }
}

/// zerocopy's name for [`byteorder`] at network order.
pub mod network_endian {
    pub use crate::byteorder::{U16, U24, U32, U64};
}

/// zerocopy's name for [`byteorder`] at big-endian order.
pub mod big_endian {
    pub use crate::byteorder::{U16, U24, U32, U64};
}
