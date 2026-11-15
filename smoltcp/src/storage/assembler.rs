//! Sorted, disjoint byte ranges charged to the receiving socket.

use alloc::vec::Vec;

use core::mem::size_of;
use core::ops::Range;

use fictionet_core::{AccountId, Backing, Fork, Mem};

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum RangeError {
    Overflow,
    Exhausted,
}

/// Nonempty ranges are ordered and separated by at least one missing byte.
/// Coordinates are relative to the next byte expected by the socket.
#[derive(Debug, Fork)]
pub(crate) struct Assembler {
    ranges: Vec<Range<usize>>,
    account: AccountId,
    room: usize,
}

impl Assembler {
    pub(crate) fn new(account: AccountId) -> Self {
        Self {
            ranges: Vec::new(),
            account,
            room: 0,
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.ranges.is_empty()
    }

    pub(crate) fn charged(&self) -> usize {
        self.room.saturating_mul(size_of::<Range<usize>>())
    }

    pub(crate) fn clear<B: Backing>(&mut self, mem: &mut Mem<B>) {
        let old = core::mem::replace(self, Self::new(self.account));
        mem.release(old.account, old.charged());
    }

    fn reserve_slot<B: Backing>(&mut self, mem: &mut Mem<B>) -> Result<(), RangeError> {
        if self.ranges.len() < self.room {
            return self
                .ranges
                .try_reserve_exact(self.room.saturating_sub(self.ranges.len()))
                .map_err(|_| RangeError::Exhausted);
        }
        let more = self.room.max(1);
        let room = self.room.checked_add(more).ok_or(RangeError::Exhausted)?;
        let bytes = more
            .checked_mul(size_of::<Range<usize>>())
            .ok_or(RangeError::Exhausted)?;
        if !mem.charge(self.account, bytes) {
            return Err(RangeError::Exhausted);
        }
        if self
            .ranges
            .try_reserve_exact(room.saturating_sub(self.ranges.len()))
            .is_err()
        {
            mem.release(self.account, bytes);
            return Err(RangeError::Exhausted);
        }
        self.room = room;
        Ok(())
    }

    /// Reserve before receiving payload, without changing any ranges.
    /// A following add and front removal needs no further allocation.
    /// Bytes arriving at the front never need a new range.
    pub(crate) fn reserve<B: Backing>(
        &mut self,
        offset: usize,
        size: usize,
        mem: &mut Mem<B>,
    ) -> Result<(), RangeError> {
        let end = offset.checked_add(size).ok_or(RangeError::Overflow)?;
        if offset == 0 || size == 0 {
            return Ok(());
        }
        let at = self.ranges.partition_point(|range| range.end < offset);
        if self.ranges.get(at).is_none_or(|range| range.start > end) {
            self.reserve_slot(mem)?;
        }
        Ok(())
    }

    fn add<B: Backing>(
        &mut self,
        offset: usize,
        size: usize,
        mem: &mut Mem<B>,
    ) -> Result<(), RangeError> {
        let end = offset.checked_add(size).ok_or(RangeError::Overflow)?;
        if size == 0 {
            return Ok(());
        }
        let at = self.ranges.partition_point(|range| range.end < offset);
        let mut merged = offset..end;
        let mut after = at;
        for range in self.ranges.iter().skip(at) {
            if range.start > merged.end {
                break;
            }
            merged.start = merged.start.min(range.start);
            merged.end = merged.end.max(range.end);
            after = after.saturating_add(1);
        }

        if at == after {
            self.reserve_slot(mem)?;
            self.ranges.push(merged);
            if let Some(tail) = self.ranges.get_mut(at..) {
                tail.rotate_right(1);
            }
        } else {
            if let Some(range) = self.ranges.get_mut(at) {
                *range = merged;
            }
            if after > at.saturating_add(1) {
                let mut position = 0usize;
                self.ranges.retain(|_| {
                    let keep = position <= at || position >= after;
                    position = position.saturating_add(1);
                    keep
                });
            }
        }
        Ok(())
    }

    /// Add bytes and consume the resulting contiguous prefix.
    /// A valid range at offset zero succeeds even when the account is full.
    pub(crate) fn add_then_remove_front<B: Backing>(
        &mut self,
        offset: usize,
        size: usize,
        mem: &mut Mem<B>,
    ) -> Result<usize, RangeError> {
        offset.checked_add(size).ok_or(RangeError::Overflow)?;
        if offset != 0 {
            self.add(offset, size, mem)?;
            if self.ranges.first().is_none_or(|range| range.start != 0) {
                return Ok(0);
            }
        }
        let mut front = if offset == 0 { size } else { 0 };
        let mut gap = false;
        self.ranges.retain_mut(|range| {
            if !gap && range.start <= front {
                front = front.max(range.end);
                false
            } else {
                gap = true;
                range.start = range.start.saturating_sub(front);
                range.end = range.end.saturating_sub(front);
                true
            }
        });
        Ok(front)
    }

    pub(crate) fn iter_data(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        self.ranges.iter().map(|range| (range.start, range.end))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn matches_bitmap(assembler: &Assembler, bitmap: &[bool]) {
        let mut previous_end = None;
        for (start, end) in assembler.iter_data() {
            assert!(start < end);
            assert!(end <= bitmap.len());
            assert!(previous_end.is_none_or(|previous| previous < start));
            previous_end = Some(end);
        }
        for (offset, present) in bitmap.iter().enumerate() {
            assert_eq!(
                assembler
                    .iter_data()
                    .any(|(start, end)| start <= offset && offset < end),
                *present
            );
        }
        assert_eq!(assembler.is_empty(), !bitmap.iter().any(|present| *present));
    }

    #[test]
    fn insertion_is_set_union_in_any_order() -> Result<(), RangeError> {
        let mut mem = Mem::heap(4096);
        let mut assembler = Assembler::new(mem.root());
        for left in 0..=8 {
            for right in left..=8 {
                for other_left in 0..=8 {
                    for other_right in other_left..=8 {
                        let mut bitmap = [false; 8];
                        for (start, end) in [(left, right), (other_left, other_right)] {
                            assembler.add(start, end - start, &mut mem)?;
                            for (offset, present) in bitmap.iter_mut().enumerate() {
                                *present |= start <= offset && offset < end;
                            }
                            matches_bitmap(&assembler, &bitmap);
                        }
                        let before: Vec<_> = assembler.iter_data().collect();
                        assembler.add(left, right - left, &mut mem)?;
                        assert!(assembler.iter_data().eq(before));
                        assembler.clear(&mut mem);
                        assert!(mem.audit().is_ok());
                    }
                }
            }
        }
        Ok(())
    }

    #[test]
    fn stream_reassembly_matches_a_bitmap() -> Result<(), RangeError> {
        let mut mem = Mem::heap(4096);
        let mut assembler = Assembler::new(mem.root());
        let mut bitmap = [false; 64];
        let mut state = 1u64;
        for _ in 0..10000 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let offset = (state as usize) % bitmap.len();
            let size = ((state >> 32) as usize) % (bitmap.len() - offset + 1);
            for (at, present) in bitmap.iter_mut().enumerate() {
                *present |= offset <= at && at < offset + size;
            }
            let prefix = bitmap.iter().take_while(|present| **present).count();
            let consumed = assembler.add_then_remove_front(offset, size, &mut mem)?;
            assert_eq!(consumed, prefix);
            bitmap.rotate_left(prefix);
            let retained = bitmap.len() - prefix;
            for present in bitmap.iter_mut().skip(retained) {
                *present = false;
            }
            matches_bitmap(&assembler, &bitmap);
            assert!(mem.audit().is_ok());
        }
        assembler.clear(&mut mem);
        assert!(mem.audit().is_ok());
        Ok(())
    }

    #[test]
    fn ranges_grow_while_the_account_can_pay() -> Result<(), RangeError> {
        let mut mem = Mem::heap(16384);
        let account = mem.root();
        let mut assembler = Assembler::new(account);
        let mut bitmap = [false; 256];
        for offset in (1..bitmap.len()).step_by(2) {
            assembler.add(offset, 1, &mut mem)?;
            for (at, present) in bitmap.iter_mut().enumerate() {
                *present |= at == offset;
            }
            matches_bitmap(&assembler, &bitmap);
            assert_eq!(mem.used(account), assembler.charged());
            assert!(mem.audit().is_ok());
        }
        assembler.clear(&mut mem);
        assert!(assembler.is_empty());
        assert_eq!(mem.used(account), assembler.charged());
        Ok(())
    }

    #[test]
    fn an_unaffordable_range_leaves_ranges_and_account_unchanged() -> Result<(), RangeError> {
        let mut mem = Mem::heap(4096);
        let account = mem.root();
        let mut assembler = Assembler::new(account);
        assembler.add(10, 3, &mut mem)?;
        let reserved = mem.room(account);
        assert!(mem.charge(account, reserved));
        let before: Vec<_> = assembler.iter_data().collect();
        let used = mem.used(account);
        assert!(matches!(
            assembler.add(1, 3, &mut mem),
            Err(RangeError::Exhausted)
        ));
        assert!(assembler.iter_data().eq(before.iter().copied()));
        assert!(matches!(
            assembler.reserve(1, 3, &mut mem),
            Err(RangeError::Exhausted)
        ));
        assert!(assembler.iter_data().eq(before));
        assert_eq!(mem.used(account), used);
        assert!(mem.audit().is_ok());
        assert!(mem.release(account, reserved));
        assembler.clear(&mut mem);
        Ok(())
    }

    #[test]
    fn preflight_pays_before_payload_is_accepted() -> Result<(), RangeError> {
        let mut mem = Mem::heap(4096);
        let account = mem.root();
        let mut assembler = Assembler::new(account);
        assembler.reserve(10, 3, &mut mem)?;
        assert!(assembler.is_empty());
        let reserved = mem.room(account);
        assert!(mem.charge(account, reserved));
        let used = mem.used(account);
        assembler.add_then_remove_front(10, 3, &mut mem)?;
        assert!(!assembler.is_empty());
        assert_eq!(mem.used(account), used);
        assert!(mem.release(account, reserved));
        assembler.clear(&mut mem);
        Ok(())
    }

    #[test]
    fn filling_and_bridging_holes_need_no_more_memory() -> Result<(), RangeError> {
        let mut mem = Mem::heap(4096);
        let account = mem.root();
        let mut assembler = Assembler::new(account);
        for offset in (1..32).step_by(2) {
            assembler.add(offset, 1, &mut mem)?;
        }
        let reserved = mem.room(account);
        assert!(mem.charge(account, reserved));
        let used = mem.used(account);
        assembler.add(2, 29, &mut mem)?;
        assembler.reserve(0, 1, &mut mem)?;
        let covered: usize = assembler.iter_data().map(|(start, end)| end - start).sum();
        let prefix = assembler.add_then_remove_front(0, 1, &mut mem)?;
        assert_eq!(prefix, covered + 1);
        assert!(assembler.is_empty());
        assembler.add_then_remove_front(10, 1, &mut mem)?;
        let before: Vec<_> = assembler.iter_data().collect();
        let consumed = assembler.add_then_remove_front(0, 3, &mut mem)?;
        assert!(
            assembler
                .iter_data()
                .zip(before)
                .all(|((start, end), (old_start, old_end))| {
                    start + consumed == old_start && end + consumed == old_end
                })
        );
        assert_eq!(mem.used(account), used);
        assert!(mem.release(account, reserved));
        assembler.clear(&mut mem);
        Ok(())
    }

    #[test]
    fn overflowing_endpoints_are_rejected_without_changes() -> Result<(), RangeError> {
        let mut mem = Mem::heap(4096);
        let account = mem.root();
        let mut assembler = Assembler::new(account);
        assembler.add(usize::MAX - 3, 3, &mut mem)?;
        let before: Vec<_> = assembler.iter_data().collect();
        let used = mem.used(account);
        for (offset, size) in [(usize::MAX, 1), (usize::MAX - 1, 2), (1, usize::MAX)] {
            assert!(matches!(
                assembler.add_then_remove_front(offset, size, &mut mem),
                Err(RangeError::Overflow)
            ));
            assert!(matches!(
                assembler.reserve(offset, size, &mut mem),
                Err(RangeError::Overflow)
            ));
            assert!(assembler.iter_data().eq(before.iter().copied()));
            assert_eq!(mem.used(account), used);
        }
        let prefix = assembler.add_then_remove_front(0, usize::MAX - 3, &mut mem)?;
        assert!(prefix >= usize::MAX - 3);
        assert!(assembler.is_empty());
        assembler.clear(&mut mem);
        Ok(())
    }

    #[test]
    fn a_fork_keeps_its_own_ranges_and_charges() -> Result<(), RangeError> {
        let mut mem = Mem::heap(4096);
        let mut assembler = Assembler::new(mem.root());
        assembler.add(1, 1, &mut mem)?;
        let (mut copy_mem, mut copy) = mem.fork(&assembler);
        let before: Vec<_> = assembler.iter_data().collect();
        assert!(copy.iter_data().eq(before.iter().copied()));
        assert_eq!(copy_mem.used(copy_mem.root()), mem.used(mem.root()));
        copy.add(3, 1, &mut copy_mem)?;
        assert!(assembler.iter_data().eq(before));
        assert!(copy_mem.used(copy_mem.root()) > mem.used(mem.root()));
        copy.add(5, 1, &mut copy_mem)?;
        let (mut spare_mem, mut spare) = copy_mem.fork(&copy);
        let account = spare_mem.root();
        let reserved = spare_mem.room(account);
        assert!(spare_mem.charge(account, reserved));
        let used = spare_mem.used(account);
        spare.reserve(7, 1, &mut spare_mem)?;
        assert!(spare.ranges.capacity() >= spare.room);
        spare.add_then_remove_front(7, 1, &mut spare_mem)?;
        assert_eq!(spare_mem.used(account), used);
        assert!(spare_mem.release(account, reserved));
        spare.clear(&mut spare_mem);
        assert!(spare_mem.audit().is_ok());
        assembler.clear(&mut mem);
        assert!(!copy.is_empty());
        copy.clear(&mut copy_mem);
        assert!(mem.audit().is_ok());
        assert!(copy_mem.audit().is_ok());
        Ok(())
    }
}
