//! Where a [`Blocks`](super::Blocks) gets its bytes: the heap, or a fixed
//! region.

use fictionet_buf::Fork;

/// Where the bytes of a proc's blocks come from. A [`Blocks`](super::Blocks)
/// asks its source for a block only after the world's budget has let the
/// proc pay for it: the charge says whether the bytes are allowed, and the
/// source says whether they exist. A refusal by either leaves the proc
/// waiting the same way.
///
/// A source is plain data, so a fork of it holds the same blocks with the
/// same bytes, and each [`Block`](Self::Block) of the original names the
/// same block in the fork.
pub trait Source: Fork {
    /// One block of bytes the source handed out.
    type Block: Clone;

    /// A block of exactly `capacity` bytes, or `None` when the source has
    /// none. The bytes are whatever was there.
    fn take(&mut self, capacity: usize) -> Option<Self::Block>;

    /// Takes `block` back.
    fn give(&mut self, block: Self::Block);

    /// How many bytes `block` has.
    fn len(&self, block: &Self::Block) -> usize;

    /// The bytes of `block`.
    fn bytes<'a>(&'a self, block: &'a Self::Block) -> &'a [u8];

    /// The bytes of `block`, to change.
    fn bytes_mut<'a>(&'a mut self, block: &'a mut Self::Block) -> &'a mut [u8];

    /// Takes in bytes that arrived from outside the proc, as a packet's,
    /// as a block of their length. Hands them back when the source has no
    /// room for them.
    fn adopt(&mut self, bytes: Box<[u8]>) -> Result<Self::Block, Box<[u8]>>;

    /// Lets `block` leave the proc, as the bytes of a packet.
    fn part_with(&mut self, block: Self::Block) -> Box<[u8]>;
}

/// The host's allocator: each block is an allocation of its own, made
/// when it is taken and freed when it is given back.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Heap;

impl Fork for Heap {
    fn fork(&self) -> Heap {
        Heap
    }
}

impl Source for Heap {
    type Block = Box<[u8]>;

    fn take(&mut self, capacity: usize) -> Option<Box<[u8]>> {
        Some(vec![0; capacity].into_boxed_slice())
    }

    fn give(&mut self, block: Box<[u8]>) {
        drop(block);
    }

    fn len(&self, block: &Box<[u8]>) -> usize {
        block.len()
    }

    fn bytes<'a>(&'a self, block: &'a Box<[u8]>) -> &'a [u8] {
        block
    }

    fn bytes_mut<'a>(&'a mut self, block: &'a mut Box<[u8]>) -> &'a mut [u8] {
        block
    }

    fn adopt(&mut self, bytes: Box<[u8]>) -> Result<Box<[u8]>, Box<[u8]>> {
        Ok(bytes)
    }

    fn part_with(&mut self, block: Box<[u8]>) -> Box<[u8]> {
        block
    }
}

/// One fixed region of memory, taken once when the region is made. Blocks
/// are carved from it and go back to it, and nothing is asked of the
/// host's allocator while the proc runs, but for the bytes of a packet
/// that leaves ([`part_with`](Source::part_with)), which the link holds.
///
/// The free part of the region is a list of spans in address order, with
/// no two touching. A block is carved from the front of the first span it
/// fits in, and a block given back joins the spans beside it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Region {
    bytes: Box<[u8]>,
    /// The free spans, in address order, none empty, no two touching.
    free: Vec<Span>,
}

/// A block of a [`Region`]: where it starts and how long it is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Span {
    start: usize,
    len: usize,
}

impl Region {
    /// A region of `capacity` bytes.
    pub fn new(capacity: usize) -> Region {
        Region {
            bytes: vec![0; capacity].into_boxed_slice(),
            free: if capacity == 0 {
                Vec::new()
            } else {
                vec![Span {
                    start: 0,
                    len: capacity,
                }]
            },
        }
    }

    /// How many bytes the region has in all.
    pub fn capacity(&self) -> usize {
        self.bytes.len()
    }

    /// How many of its bytes are free.
    pub fn free(&self) -> usize {
        self.free.iter().map(|span| span.len).sum()
    }
}

impl Fork for Region {
    fn fork(&self) -> Region {
        self.clone()
    }
}

impl Source for Region {
    type Block = Span;

    fn take(&mut self, capacity: usize) -> Option<Span> {
        if capacity == 0 {
            return Some(Span { start: 0, len: 0 });
        }
        let at = self.free.iter().position(|span| span.len >= capacity)?;
        let span = &mut self.free[at];
        let block = Span {
            start: span.start,
            len: capacity,
        };
        span.start += capacity;
        span.len -= capacity;
        if span.len == 0 {
            self.free.remove(at);
        }
        Some(block)
    }

    fn give(&mut self, block: Span) {
        if block.len == 0 {
            return;
        }
        let at = self.free.partition_point(|span| span.start < block.start);
        let joins_before = at > 0 && {
            let before = &self.free[at - 1];
            before.start + before.len == block.start
        };
        let joins_after = at < self.free.len() && block.start + block.len == self.free[at].start;
        match (joins_before, joins_after) {
            (true, true) => {
                let after = self.free.remove(at);
                self.free[at - 1].len += block.len + after.len;
            }
            (true, false) => self.free[at - 1].len += block.len,
            (false, true) => {
                self.free[at].start = block.start;
                self.free[at].len += block.len;
            }
            (false, false) => self.free.insert(at, block),
        }
    }

    fn len(&self, block: &Span) -> usize {
        block.len
    }

    fn bytes<'a>(&'a self, block: &'a Span) -> &'a [u8] {
        &self.bytes[block.start..block.start + block.len]
    }

    fn bytes_mut<'a>(&'a mut self, block: &'a mut Span) -> &'a mut [u8] {
        &mut self.bytes[block.start..block.start + block.len]
    }

    fn adopt(&mut self, bytes: Box<[u8]>) -> Result<Span, Box<[u8]>> {
        let Some(mut block) = self.take(bytes.len()) else {
            return Err(bytes);
        };
        self.bytes_mut(&mut block).copy_from_slice(&bytes);
        Ok(block)
    }

    fn part_with(&mut self, block: Span) -> Box<[u8]> {
        let bytes = self.bytes(&block).into();
        self.give(block);
        bytes
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A fixed walk of takes and gives from a small generator, so the test
    /// needs no source of randomness.
    fn walk(mut state: u64) -> impl FnMut() -> u64 {
        move || {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            state >> 33
        }
    }

    #[test]
    fn blocks_never_overlap_stay_in_the_region_and_all_come_back() {
        let mut region = Region::new(4096);
        let mut next = walk(7);
        let mut out: Vec<Span> = Vec::new();
        for _ in 0..2000 {
            if !next().is_multiple_of(3) {
                let capacity = (next() % 300) as usize + 1;
                let before = region.free();
                match region.take(capacity) {
                    Some(block) => {
                        assert_eq!(block.len, capacity);
                        assert!(block.start + block.len <= region.capacity());
                        for other in &out {
                            let apart = block.start + block.len <= other.start
                                || other.start + other.len <= block.start;
                            assert!(apart, "{block:?} overlaps {other:?}");
                        }
                        assert_eq!(region.free(), before - capacity);
                        out.push(block);
                    }
                    None => {
                        // Refused only when no free span is long enough.
                        assert!(region.free.iter().all(|span| span.len < capacity));
                        assert_eq!(region.free(), before);
                    }
                }
            } else if !out.is_empty() {
                let block = out.swap_remove(next() as usize % out.len());
                let (before, len) = (region.free(), block.len);
                region.give(block);
                assert_eq!(region.free(), before + len);
            }
            // The free list stays in order with no two spans touching.
            for pair in region.free.windows(2) {
                assert!(pair[0].start + pair[0].len < pair[1].start);
            }
            let held: usize = out.iter().map(|block| block.len).sum();
            assert_eq!(held + region.free(), region.capacity());
        }
        for block in out {
            region.give(block);
        }
        assert_eq!(
            region.free,
            [Span {
                start: 0,
                len: 4096
            }]
        );
    }

    #[test]
    fn a_block_keeps_its_bytes_while_others_come_and_go() {
        let mut region = Region::new(256);
        let mut kept = region.take(16).unwrap();
        region.bytes_mut(&mut kept).fill(0xAB);
        let other = region.take(100).unwrap();
        let mut third = region.take(50).unwrap();
        region.bytes_mut(&mut third).fill(0xCD);
        region.give(other);
        let mut again = region.take(80).unwrap();
        region.bytes_mut(&mut again).fill(0xEF);
        assert!(region.bytes(&kept).iter().all(|byte| *byte == 0xAB));
        assert!(region.bytes(&third).iter().all(|byte| *byte == 0xCD));
    }

    #[test]
    fn a_fork_has_the_same_blocks_and_changes_alone() {
        let mut region = Region::new(64);
        let mut block = region.take(8).unwrap();
        region.bytes_mut(&mut block).fill(1);
        let mut fork = region.fork();
        let mut theirs = block.clone();
        fork.bytes_mut(&mut theirs).fill(2);
        assert!(region.bytes(&block).iter().all(|byte| *byte == 1));
        assert!(fork.bytes(&theirs).iter().all(|byte| *byte == 2));
        assert_eq!(fork.free(), region.free());
    }
}
