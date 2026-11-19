//! Owned ranges of the buffers held by a machine.

use crate::Source;

/// An owned buffer and a range of it.
#[derive(Clone, Debug)]
pub struct Piece<B> {
    bytes: B,
    start: usize,
    end: usize,
}

impl<B: AsRef<[u8]>> Piece<B> {
    /// All of `bytes`.
    pub fn new(bytes: B) -> Self {
        let end = bytes.as_ref().len();
        Self {
            bytes,
            start: 0,
            end,
        }
    }

    /// The count of bytes left in the range.
    pub const fn len(&self) -> usize {
        self.end.saturating_sub(self.start)
    }

    /// Whether the range is empty.
    pub const fn is_empty(&self) -> bool {
        self.start >= self.end
    }

    /// Where the range starts in the buffer.
    pub const fn start(&self) -> usize {
        self.start
    }

    /// The whole buffer, for reading positions counted in it.
    pub const fn buffer(&self) -> &B {
        &self.bytes
    }

    /// Keeps at most the first `len` bytes of the range.
    pub const fn truncate(&mut self, len: usize) {
        if len < self.len() {
            self.end = self.start.saturating_add(len);
        }
    }

    /// Puts the range inside the buffer, `start <= end <= len`, keeping
    /// the bytes it shows. Every piece this API builds is already so; a
    /// machine calls this on what crosses its port, so its proofs need not
    /// assume where the piece came from.
    pub fn normalize_bounds(&mut self) {
        let capacity = self.bytes.as_ref().len();
        if self.start > capacity {
            self.start = capacity;
        }
        if self.end > capacity {
            self.end = capacity;
        }
        if self.end < self.start {
            self.end = self.start;
        }
    }
}

impl<B: AsRef<[u8]>> AsRef<[u8]> for Piece<B> {
    fn as_ref(&self) -> &[u8] {
        match self.bytes.as_ref().get(self.start..self.end) {
            Some(bytes) => bytes,
            None => &[],
        }
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]>> AsMut<[u8]> for Piece<B> {
    fn as_mut(&mut self) -> &mut [u8] {
        let bytes = self.bytes.as_mut();
        let (start, end) = if self.start <= self.end && self.end <= bytes.len() {
            (self.start, self.end)
        } else {
            (0, 0)
        };
        &mut bytes[start..end]
    }
}

impl<B: AsRef<[u8]>> Source<u8> for Piece<B> {
    fn next(&mut self) -> Option<u8> {
        if self.is_empty() {
            return None;
        }
        // `match`, not `?`: Aeneas turns `?` on an Option into an axiom.
        let byte = match self.bytes.as_ref().get(self.start) {
            Some(byte) => *byte,
            None => return None,
        };
        self.start = match self.start.checked_add(1) {
            Some(start) => start,
            None => return None,
        };
        Some(byte)
    }

    fn ready(&self) -> &[u8] {
        self.as_ref()
    }

    fn skip(&mut self, n: usize) {
        self.start = self.start.saturating_add(n.min(self.len()));
    }
}

/// Takes the first `n` bytes. The whole piece moves; a partial piece
/// gets a second owner of the buffer.
pub fn take<B: AsRef<[u8]> + Clone>(held: &mut Option<Piece<B>>, n: usize) -> Option<Piece<B>> {
    // Not named `piece`: a binding named like its module breaks Aeneas's Lean.
    let Some(mut whole) = held.take() else {
        return None;
    };
    if n >= whole.len() {
        return Some(whole);
    }
    let end = whole.start.saturating_add(n);
    let front = Piece {
        bytes: whole.bytes.clone(),
        start: whole.start,
        end,
    };
    whole.start = end;
    *held = Some(whole);
    Some(front)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mutation_is_confined_to_the_unread_range() {
        let original = [7u8; 32];
        for start in 0..=original.len() {
            for length in 0..=original.len().saturating_sub(start) {
                let mut piece = Piece::new(original);
                for _ in 0..start {
                    let _ = piece.next();
                }
                piece.truncate(length);
                let replacement = 19;
                piece.as_mut().fill(replacement);
                let end = start.saturating_add(length);
                assert!(piece.buffer().iter().zip(original).enumerate().all(
                    |(at, (byte, old))| *byte
                        == if at >= start && at < end {
                            replacement
                        } else {
                            old
                        }
                ));
            }
        }
    }

    struct Plain<'a>(&'a [u8]);
    impl AsRef<[u8]> for Plain<'_> {
        fn as_ref(&self) -> &[u8] {
            self.0
        }
    }

    struct Observed<'a> {
        bytes: &'a [u8],
        generation: usize,
    }
    impl AsRef<[u8]> for Observed<'_> {
        fn as_ref(&self) -> &[u8] {
            self.bytes
        }
    }
    impl Clone for Observed<'_> {
        fn clone(&self) -> Self {
            Self {
                bytes: self.bytes,
                generation: self.generation.saturating_add(1),
            }
        }
    }

    #[test]
    fn pulling_and_truncating_a_nonclone_buffer_preserves_its_identity() {
        let bytes = [1, 2, 3, 4, 5];
        for used in 0..=bytes.len() {
            let mut piece = Piece::new(Plain(&bytes));
            for byte in bytes.iter().take(used) {
                assert_eq!(piece.next(), Some(*byte));
            }
            assert_eq!(
                piece.as_ref(),
                bytes
                    .get(used..)
                    .into_iter()
                    .flatten()
                    .copied()
                    .collect::<alloc::vec::Vec<_>>()
            );
            assert_eq!(piece.buffer().as_ref().as_ptr(), bytes.as_ptr());
            for keep in [0, 1, bytes.len(), usize::MAX] {
                let mut narrowed = Piece::new(Plain(piece.as_ref()));
                narrowed.truncate(keep);
                assert_eq!(narrowed.len(), piece.len().min(keep));
                assert!(piece.as_ref().starts_with(narrowed.as_ref()));
            }
        }
    }

    #[test]
    fn splits_partition_the_unread_range_and_clone_only_the_front_part() {
        let bytes = [1, 2, 3, 4, 5];
        for consumed in 0..=bytes.len() {
            for n in [0, 1, 2, 5, usize::MAX] {
                let mut piece = Piece::new(Observed {
                    bytes: &bytes,
                    generation: 0,
                });
                for _ in 0..consumed {
                    piece.next();
                }
                let left = piece.len();
                let mut held = Some(piece);
                let Some(front) = take(&mut held, n) else {
                    panic!("a held piece is returned");
                };
                assert_eq!(front.len(), n.min(left));
                assert_eq!(front.buffer().generation, usize::from(n < left));
                let mut joined = front.as_ref().to_vec();
                if let Some(back) = held {
                    assert!(n < left);
                    assert_eq!(back.start(), front.start().saturating_add(front.len()));
                    assert_eq!(back.buffer().generation, 0);
                    joined.extend(back.as_ref());
                } else {
                    assert!(n >= left);
                }
                assert_eq!(Some(joined.as_slice()), bytes.get(consumed..));
            }
        }
        let mut absent: Option<Piece<Observed<'_>>> = None;
        assert!(take(&mut absent, 1).is_none());
    }

    #[test]
    fn normalizing_bounds_keeps_the_bytes_from_start_and_makes_len_their_count() {
        let bytes = [3u8, 1, 4, 1, 5, 9, 2, 6];
        let capacity = bytes.len();
        for start in 0..=capacity + 2 {
            for end in 0..=capacity + 2 {
                let mut piece = Piece { bytes, start, end };
                // What the range means: the bytes from `start`, at most
                // `end - start` of them.
                let shown: alloc::vec::Vec<u8> = bytes
                    .iter()
                    .skip(start)
                    .take(end.saturating_sub(start))
                    .copied()
                    .collect();
                piece.normalize_bounds();
                assert!(piece.start <= piece.end && piece.end <= capacity);
                assert_eq!(piece.as_ref(), shown.as_slice());
                assert_eq!(piece.len(), shown.len());
                if start <= end && end <= capacity {
                    assert_eq!((piece.start, piece.end), (start, end));
                }
            }
        }
    }

    #[test]
    fn skipping_a_run_matches_pulling_its_bytes() {
        let bytes = [0, 255, 127, 32, 13, 10, 1];
        for used in 0..=bytes.len() {
            for keep in 0..=bytes.len() {
                for skip in [0, 1, 3, bytes.len(), usize::MAX] {
                    let mut run = Piece::new(Plain(&bytes));
                    let mut single = Piece::new(Plain(&bytes));
                    run.skip(used);
                    single.skip(used);
                    run.truncate(keep);
                    single.truncate(keep);
                    let take = skip.min(run.ready().len());
                    run.skip(skip);
                    for _ in 0..take {
                        single.next();
                    }
                    assert_eq!(run.ready(), single.ready());
                    assert_eq!(run.start(), single.start());
                    assert_eq!(run.buffer().as_ref().as_ptr(), bytes.as_ptr());
                    while let Some(byte) = single.next() {
                        assert_eq!(run.next(), Some(byte));
                    }
                    assert!(run.next().is_none());
                }
            }
        }
    }
}
