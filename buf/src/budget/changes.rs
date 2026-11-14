//! The changes a budget makes to its counts, each applied to one count by
//! one read-modify-write: what a take makes of the bytes used, and what
//! noting a refused need or meeting it makes of the least need noted.
//!
//! A take asks how much fits of the room it finds, through a `fits`
//! function: [`exactly`], [`within`] or [`units`].

use std::ops::RangeInclusive;

/// A take: `used` plus what `fits` says of the room that `limit` leaves,
/// or nothing when `fits` says nothing fits.
pub fn take(
    limit: usize,
    fits: impl Fn(usize) -> Option<usize>,
) -> impl Fn(usize) -> Option<usize> {
    move |used| fits(limit.saturating_sub(used)).map(|take| used + take)
}

/// A refused charge noting that it needs `need`: the least need noted
/// becomes `need` if none was noted (0) or `need` is less.
pub fn note_need(need: usize) -> impl Fn(usize) -> Option<usize> {
    move |wanted| (wanted == 0 || need < wanted).then_some(need)
}

/// A release that leaves `room`: the least need noted is cleared if one
/// was noted and `room` meets it.
pub fn meet_need(room: usize) -> impl Fn(usize) -> Option<usize> {
    move |wanted| (wanted != 0 && wanted <= room).then_some(0)
}

/// Exactly `bytes`, if they fit in the room.
pub fn exactly(bytes: usize) -> impl Fn(usize) -> Option<usize> {
    move |room| (bytes <= room).then_some(bytes)
}

/// As much of `want` as fits in the room: its end if there is room, less
/// if not, and nothing if not even its start fits.
pub fn within(want: RangeInclusive<usize>) -> impl Fn(usize) -> Option<usize> {
    let (least, most) = want.into_inner();
    move |room| {
        let take = most.min(room);
        (take >= least).then_some(take)
    }
}

/// As many whole `unit`s of bytes as fit within `units`, in bytes, or
/// nothing if fewer than its start fit. `unit` is not 0.
pub fn units(units: RangeInclusive<usize>, unit: usize) -> impl Fn(usize) -> Option<usize> {
    let (least, most) = units.into_inner();
    move |room| {
        let take = most.min(room / unit);
        (take >= least).then_some(take * unit)
    }
}
