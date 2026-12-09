//! Storage the caller hands in: a borrowed slice or, with the `alloc`
//! feature, an owned vector.
//!
//! Matches smoltcp's `ManagedSlice`, so `SocketBuffer::new(vec![0; 1024])`
//! and `SocketBuffer::new(&mut array[..])` both work.

#[cfg(feature = "alloc")]
use alloc::vec::Vec;

/// A slice the caller hands in for as long as `'a`, or a vector the caller
/// gives away when `alloc` is enabled.
#[derive(Debug)]
pub enum ManagedSlice<'a, T> {
    /// Borrowed storage.
    Borrowed(&'a mut [T]),
    /// Owned storage.
    #[cfg(feature = "alloc")]
    Owned(Vec<T>),
}

impl<'a, T: 'a> From<&'a mut [T]> for ManagedSlice<'a, T> {
    #[inline]
    fn from(slice: &'a mut [T]) -> Self {
        Self::Borrowed(slice)
    }
}

impl<'a, T: 'a, const N: usize> From<&'a mut [T; N]> for ManagedSlice<'a, T> {
    #[inline]
    fn from(array: &'a mut [T; N]) -> Self {
        Self::Borrowed(&mut array[..])
    }
}

#[cfg(feature = "alloc")]
impl<T> From<Vec<T>> for ManagedSlice<'_, T> {
    #[inline]
    fn from(vec: Vec<T>) -> Self {
        Self::Owned(vec)
    }
}

impl<T> AsRef<[T]> for ManagedSlice<'_, T> {
    #[inline]
    fn as_ref(&self) -> &[T] {
        match self {
            Self::Borrowed(slice) => slice,
            #[cfg(feature = "alloc")]
            Self::Owned(vec) => vec,
        }
    }
}

impl<T> AsMut<[T]> for ManagedSlice<'_, T> {
    #[inline]
    fn as_mut(&mut self) -> &mut [T] {
        match self {
            Self::Borrowed(slice) => slice,
            #[cfg(feature = "alloc")]
            Self::Owned(vec) => vec,
        }
    }
}

impl<T> core::ops::Deref for ManagedSlice<'_, T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        self.as_ref()
    }
}

impl<T> core::ops::DerefMut for ManagedSlice<'_, T> {
    fn deref_mut(&mut self) -> &mut [T] {
        self.as_mut()
    }
}

/// Copies `dst.len().min(src.len())` octets from the start of `src` into the
/// start of `dst`, returning the count copied. Never panics.
#[inline]
#[deny(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::unreachable,
    clippy::todo,
    clippy::unimplemented,
    clippy::arithmetic_side_effects,
    clippy::string_slice
)]
pub(crate) fn copy_prefix(dst: &mut [u8], src: &[u8]) -> usize {
    let n = dst.len().min(src.len());
    for (d, s) in dst.iter_mut().zip(src.iter()) {
        *d = *s;
    }
    n
}

/// Copies the first `N` octets of `src` into an array, or `None` when
/// `src.len() < N`. Never panics.
#[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
#[inline]
#[deny(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::unreachable,
    clippy::todo,
    clippy::unimplemented,
    clippy::arithmetic_side_effects,
    clippy::string_slice
)]
pub(crate) fn copy_array<const N: usize>(src: &[u8]) -> Option<[u8; N]> {
    src.get(..N).and_then(|head| head.try_into().ok())
}

/// Moves `buf[from..end]` down to `buf[dst_start..]` when
/// `dst_start < from <= end <= buf.len()`. Leaves `buf` unchanged if any
/// bound is out of order or out of range. Never panics.
#[inline]
#[deny(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::unreachable,
    clippy::todo,
    clippy::unimplemented,
    clippy::arithmetic_side_effects,
    clippy::string_slice
)]
pub(crate) fn shift_left<T: Copy>(buf: &mut [T], from: usize, end: usize, dst_start: usize) {
    let end = end.min(buf.len());
    if dst_start >= from || from >= end {
        return;
    }
    let mut dst = dst_start;
    let mut src = from;
    while src < end {
        if let Some(&item) = buf.get(src)
            && let Some(slot) = buf.get_mut(dst)
        {
            *slot = item;
        }
        dst = dst.saturating_add(1);
        src = src.saturating_add(1);
    }
}

/// The storage laws clause by clause (#64). Lean states the laws a top
/// theorem takes of the storage a layer is given (`SliceLawful`,
/// `RowsLawful` and `PlacesLawful`, `base/core/verification/StorageLaws.lean`;
/// `PlacesLawful` as restated on #64: a successful `place` does not lower
/// the count and leaves the place below it). `net` is not translated, so
/// for `net`'s own storage each clause is one function here, and each
/// storage kind runs it in a Kani harness named after the kind, the bound
/// and the clause, with the index and the values symbolic.
///
/// A row has no `PartialEq`, and Kani cannot compare a row's octets (the
/// unused octets of its enums read differently each time, and a TCP row's
/// 1,568 octets exhaust memory), so a row is followed by where it is: a
/// row read at the same place, which no write touched, is the same row;
/// a row read where it was written is the row written. Where a row has a
/// field to read (`key`: a UDP row's port, symbolic), the harness reads it
/// as well.
#[cfg(kani)]
pub(crate) mod laws {
    use fictionet_core::layer::{Places, Rows};

    /// `SliceLawful` (`base/core/verification/StorageLaws.lean`) for `x`.
    /// `as_ref` and `as_mut` show the same slice, and what is written back
    /// through `as_mut` at that length (`new`'s first elements, as many as
    /// the slice holds) is what `as_ref` then shows.
    pub(crate) fn slice_lawful<T, S, const N: usize>(x: &mut S, new: &[T; N])
    where
        T: Copy + PartialEq,
        S: AsRef<[T]> + AsMut<[T]>,
    {
        let shown = x.as_ref();
        let len = shown.len();
        kani::assume(len <= N);
        let mut seen = *new;
        for k in 0..N {
            if k < len {
                seen[k] = shown[k];
            }
        }
        let view = x.as_mut();
        assert!(view.len() == len);
        for k in 0..N {
            if k < len {
                assert!(view[k] == seen[k]);
            }
        }
        for k in 0..N {
            if k < len {
                view[k] = new[k];
            }
        }
        let shown = x.as_ref();
        assert!(shown.len() == len);
        for k in 0..N {
            if k < len {
                assert!(shown[k] == new[k]);
            }
        }
    }

    /// Where a row is, and what its key reads.
    pub(crate) type Seen<K> = Option<(usize, K)>;

    /// What `rows` shows at `at`.
    pub(crate) fn look<T, K, R: Rows<T>>(rows: &R, at: usize, key: fn(&T) -> K) -> Seen<K> {
        rows.row(at)
            .map(|row| (core::ptr::from_ref(row).addr(), key(row)))
    }

    /// Whether the row at `a` and the row at `b` share no octet.
    const fn apart<T>(a: usize, b: usize) -> bool {
        let size = size_of::<T>();
        a.saturating_add(size) <= b || b.saturating_add(size) <= a
    }

    /// A slice as its rows and places show it: where it is, its length, and
    /// what `place` reads of each element, for up to `N` elements.
    pub(crate) fn shape<T, P: Copy, const N: usize>(
        s: &[T],
        place: fn(&T) -> P,
        none: P,
    ) -> (usize, usize, [P; N]) {
        assert!(s.len() <= N);
        let mut seen = [none; N];
        for (k, kept) in seen.iter_mut().enumerate() {
            if let Some(element) = s.get(k) {
                *kept = place(element);
            }
        }
        (s.as_ptr().addr(), s.len(), seen)
    }

    /// Storage whose whole state, as its rows and places show it, a harness
    /// can keep and compare, for the clauses that say a call changed
    /// nothing (`t' = t`).
    pub(crate) trait Whole {
        /// The state kept.
        type Was: PartialEq;
        /// The state now.
        fn keep(&self) -> Self::Was;
    }

    /// `RowsLawful`, first clause: `row` and `row_mut` read the same row.
    pub(crate) fn rows_row_mut_reads_row<T, R: Rows<T>>(rows: &mut R, at: usize) {
        let seen = rows.row(at).map(|row| core::ptr::from_ref(row).addr());
        let got = rows.row_mut(at).map(|row| core::ptr::from_mut(row).addr());
        kani::cover!(got.is_some(), "a row is there");
        assert!(seen == got);
    }

    /// `RowsLawful`, second clause: a row written back through `row_mut` is
    /// read back as written, the count and every other row unchanged.
    pub(crate) fn rows_write_back_reads_back<T, K: PartialEq, R: Rows<T>>(
        rows: &mut R,
        at: usize,
        other: usize,
        new: T,
        key: fn(&T) -> K,
    ) {
        let count = rows.count();
        let seen = look(rows, other, key);
        let written = key(&new);
        if let Some(row) = rows.row_mut(at) {
            *row = new;
            let place = core::ptr::from_mut(row).addr();
            kani::cover!(
                other != at && seen.is_some(),
                "another row is read after the write"
            );
            assert!(rows.count() == count);
            if other == at {
                assert!(look(rows, at, key) == Some((place, written)));
            } else {
                assert!(look(rows, other, key) == seen);
                assert!(
                    seen.as_ref()
                        .is_none_or(|(there, _)| apart::<T>(place, *there))
                );
            }
        }
    }

    /// `RowsLawful`, third clause: there is no row from the count on.
    pub(crate) fn rows_none_from_count<T, R: Rows<T>>(rows: &R, at: usize) {
        kani::assume(at >= rows.count());
        assert!(rows.row(at).is_none());
    }

    /// `RowsLawful`, fourth clause: writing back nothing where there was
    /// nothing changes nothing.
    pub(crate) fn rows_empty_write_back_keeps<T, R: Rows<T> + Whole>(rows: &mut R, at: usize) {
        let was = rows.keep();
        let empty = rows.row_mut(at).is_none();
        kani::cover!(empty, "no row there");
        if empty {
            assert!(rows.keep() == was);
        }
    }

    /// `PlacesLawful` (as restated on #64), first clause: a row put into a
    /// place was put into an empty one and is read there; the count does
    /// not fall and is past the place; every other row is unchanged.
    pub(crate) fn places_place_into_empty_reads_back<T, K: PartialEq, R: Places<T>>(
        rows: &mut R,
        at: usize,
        other: usize,
        row: T,
        key: fn(&T) -> K,
    ) {
        let empty = rows.row(at).is_none();
        let count = rows.count();
        let seen = look(rows, other, key);
        let placed = key(&row);
        if rows.place(at, row).is_ok() {
            kani::cover!(
                other != at && seen.is_some(),
                "another row is read after the place"
            );
            assert!(empty);
            let now = rows.count();
            assert!(count <= now && at < now);
            let there = look(rows, at, key);
            assert!(there.as_ref().is_some_and(|(_, k)| *k == placed));
            if other != at {
                assert!(look(rows, other, key) == seen);
                if let (Some((place, _)), Some((kept, _))) = (there, seen) {
                    assert!(apart::<T>(place, kept));
                }
            }
        }
    }

    /// `PlacesLawful`, second clause: a refused `place` changes nothing.
    pub(crate) fn places_refused_place_keeps<T, R: Places<T> + Whole>(
        rows: &mut R,
        at: usize,
        row: T,
    ) {
        let was = rows.keep();
        let refused = rows.place(at, row).is_err();
        kani::cover!(refused, "a place is refused");
        if refused {
            assert!(rows.keep() == was);
        }
    }

    /// `PlacesLawful`, third clause: a row taken out was there, and the
    /// place then reads empty, the count and every other row unchanged.
    pub(crate) fn places_take_was_there<T, K: PartialEq, R: Places<T>>(
        rows: &mut R,
        at: usize,
        other: usize,
        key: fn(&T) -> K,
    ) {
        let count = rows.count();
        let there = look(rows, at, key);
        let seen = look(rows, other, key);
        if let Some(row) = rows.take(at) {
            kani::cover!(
                other != at && seen.is_some(),
                "another row is read after the take"
            );
            assert!(there.as_ref().is_some_and(|(_, k)| *k == key(&row)));
            assert!(rows.count() == count);
            if other == at {
                assert!(rows.row(at).is_none());
            } else {
                assert!(look(rows, other, key) == seen);
            }
        }
    }

    /// `PlacesLawful`, fourth clause: an empty `take` changes nothing.
    pub(crate) fn places_empty_take_keeps<T, R: Places<T> + Whole>(rows: &mut R, at: usize) {
        let was = rows.keep();
        let empty = rows.take(at).is_none();
        kani::cover!(empty, "nothing to take");
        if empty {
            assert!(rows.keep() == was);
        }
    }
}

#[cfg(kani)]
mod kani_proofs {
    use super::laws::slice_lawful;
    use super::{ManagedSlice, copy_prefix, shift_left};

    /// `SliceLawful` for a borrowed `ManagedSlice` of up to 4 octets: the
    /// length, the octets it holds and the octets written back symbolic.
    #[kani::proof]
    #[kani::unwind(5)]
    fn managed_slice_borrowed_len4_slice_lawful() {
        let mut backing: [u8; 4] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= 4);
        let new: [u8; 4] = kani::any();
        let mut ms = ManagedSlice::from(&mut backing[..len]);
        slice_lawful(&mut ms, &new);
    }

    /// `SliceLawful` for an owned `ManagedSlice` of up to 4 octets: the
    /// length, the octets it holds and the octets written back symbolic.
    #[cfg(feature = "alloc")]
    #[kani::proof]
    #[kani::unwind(5)]
    fn managed_slice_owned_len4_slice_lawful() {
        let backing: [u8; 4] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= 4);
        let new: [u8; 4] = kani::any();
        let mut ms = ManagedSlice::from(backing[..len].to_vec());
        slice_lawful(&mut ms, &new);
    }

    #[kani::proof]
    #[kani::unwind(9)]
    fn kani_copy_prefix_and_shift_left_no_panic() {
        let mut dst: [u8; 6] = kani::any();
        let src: [u8; 6] = kani::any();
        let dst_len: usize = kani::any();
        let src_len: usize = kani::any();
        kani::assume(dst_len <= 6 && src_len <= 6);
        let copied = copy_prefix(&mut dst[..dst_len], &src[..src_len]);
        assert!(copied == dst_len.min(src_len));
        for i in 0..copied {
            assert!(dst[i] == src[i]);
        }

        let mut buf: [u8; 6] = kani::any();
        let orig = buf;
        let from: usize = kani::any();
        let end: usize = kani::any();
        let dst_start: usize = kani::any();
        shift_left(&mut buf, from, end, dst_start);
        if dst_start < from && from < end && end <= 6 {
            let count = end - from;
            for i in 0..count {
                assert!(buf[dst_start + i] == orig[from + i]);
            }
        }
    }
}
