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

pub use fictionet_pz_derive::{FromBytes, Immutable, IntoBytes, KnownLayout, Unaligned};

/// The source or destination is shorter than the type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SizeError;

/// The first `N` octets of `source` as an array, and the rest; `None` when
/// `source` is shorter than `N`. The one length check on the read side.
#[inline(always)]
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
#[inline(always)]
#[must_use]
pub const fn take(source: &[u8], count: usize) -> Option<(&[u8], &[u8])> {
    if source.len() < count {
        return None;
    }
    Some(source.split_at(count))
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
    #[inline(always)]
    pub const fn from_parts(value: T, bytes: &'a [u8]) -> Self {
        Ref { value, bytes }
    }
    /// The octets behind this view.
    #[inline(always)]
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
    #[inline(always)]
    pub fn from_prefix(source: &'a [u8]) -> Result<(Self, &'a [u8]), SizeError> {
        T::ref_from_prefix(source)
    }
}

impl<B, T> core::ops::Deref for Ref<B, T> {
    type Target = T;
    #[inline(always)]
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

    impl U16 {
        /// `n` in network order.
        #[inline(always)]
        #[must_use]
        pub const fn new(n: u16) -> Self {
            Self(n.to_be_bytes())
        }
        /// The number the two octets give.
        #[inline(always)]
        #[must_use]
        pub const fn get(self) -> u16 {
            u16::from_be_bytes(self.0)
        }
        /// Stores `n` in network order.
        #[inline(always)]
        pub const fn set(&mut self, n: u16) {
            self.0 = n.to_be_bytes();
        }
    }
    impl U32 {
        /// `n` in network order.
        #[inline(always)]
        #[must_use]
        pub const fn new(n: u32) -> Self {
            Self(n.to_be_bytes())
        }
        /// The number the four octets give.
        #[inline(always)]
        #[must_use]
        pub const fn get(self) -> u32 {
            u32::from_be_bytes(self.0)
        }
        /// Stores `n` in network order.
        #[inline(always)]
        pub const fn set(&mut self, n: u32) {
            self.0 = n.to_be_bytes();
        }
    }
    impl U64 {
        /// `n` in network order.
        #[inline(always)]
        #[must_use]
        pub const fn new(n: u64) -> Self {
            Self(n.to_be_bytes())
        }
        /// The number the eight octets give.
        #[inline(always)]
        #[must_use]
        pub const fn get(self) -> u64 {
            u64::from_be_bytes(self.0)
        }
        /// Stores `n` in network order.
        #[inline(always)]
        pub const fn set(&mut self, n: u64) {
            self.0 = n.to_be_bytes();
        }
    }

    impl U16 {
        /// Bits `shift..shift + w` of the number, counted from the least
        /// significant bit, where `mask` is `2^w - 1`.
        #[inline(always)]
        #[must_use]
        pub const fn bits(self, shift: u32, mask: u16) -> u16 {
            (self.get() >> shift) & mask
        }
        /// Sets bits `shift..shift + w` from the low `w` bits of `v`, where
        /// `mask` is `2^w - 1`; every other bit stays.
        #[inline(always)]
        pub const fn set_bits(&mut self, shift: u32, mask: u16, v: u16) {
            self.set((self.get() & !(mask << shift)) | ((v & mask) << shift));
        }
    }
    impl U32 {
        /// Bits `shift..shift + w` of the number, counted from the least
        /// significant bit, where `mask` is `2^w - 1`.
        #[inline(always)]
        #[must_use]
        pub const fn bits(self, shift: u32, mask: u32) -> u32 {
            (self.get() >> shift) & mask
        }
        /// Sets bits `shift..shift + w` from the low `w` bits of `v`, where
        /// `mask` is `2^w - 1`; every other bit stays.
        #[inline(always)]
        pub const fn set_bits(&mut self, shift: u32, mask: u32, v: u32) {
            self.set((self.get() & !(mask << shift)) | ((v & mask) << shift));
        }
    }
    impl U64 {
        /// Bits `shift..shift + w` of the number, counted from the least
        /// significant bit, where `mask` is `2^w - 1`.
        #[inline(always)]
        #[must_use]
        pub const fn bits(self, shift: u32, mask: u64) -> u64 {
            (self.get() >> shift) & mask
        }
        /// Sets bits `shift..shift + w` from the low `w` bits of `v`, where
        /// `mask` is `2^w - 1`; every other bit stays.
        #[inline(always)]
        pub const fn set_bits(&mut self, shift: u32, mask: u64, v: u64) {
            self.set((self.get() & !(mask << shift)) | ((v & mask) << shift));
        }
    }
    impl FromWire<2> for U16 {
        #[inline(always)]
        fn from_wire(octets: [u8; 2]) -> Self {
            Self(octets)
        }
    }
    impl IntoWire<2> for U16 {
        #[inline(always)]
        fn to_wire(&self) -> [u8; 2] {
            self.0
        }
    }
    impl FromWire<4> for U32 {
        #[inline(always)]
        fn from_wire(octets: [u8; 4]) -> Self {
            Self(octets)
        }
    }
    impl IntoWire<4> for U32 {
        #[inline(always)]
        fn to_wire(&self) -> [u8; 4] {
            self.0
        }
    }
    impl FromWire<8> for U64 {
        #[inline(always)]
        fn from_wire(octets: [u8; 8]) -> Self {
            Self(octets)
        }
    }
    impl IntoWire<8> for U64 {
        #[inline(always)]
        fn to_wire(&self) -> [u8; 8] {
            self.0
        }
    }
}

/// zerocopy's name for [`byteorder`] at network order.
pub mod network_endian {
    pub use crate::byteorder::{U16, U32, U64};
}

/// zerocopy's name for [`byteorder`] at big-endian order.
pub mod big_endian {
    pub use crate::byteorder::{U16, U32, U64};
}
