//! A ring of octets on storage the caller gives once: the send buffer and
//! the receive buffer of a connection.

use fictionet_codec::checksum::Internet;

/// A ring of octets: `len` octets from `start`, wrapping at the storage's
/// end. The storage `B` is the caller's (an array, a boxed slice).
#[derive(Clone, Debug)]
pub struct Ring<B> {
    /// The storage, `size` octets long, or of any length in the row of a
    /// released connection in TIME-WAIT (`Tcp::refit`).
    pub(crate) storage: B,
    /// The ring's capacity.
    pub(crate) size: usize,
    /// Where the first octet lies.
    pub(crate) start: usize,
    /// How many octets the ring holds.
    pub(crate) len: usize,
}

/// The place `at` of a ring of `capacity` octets, where `at` is less than
/// twice the capacity: every place a ring works out is its start (below
/// the capacity) plus at most the capacity.
#[inline]
const fn wrap(at: usize, capacity: usize) -> usize {
    if at < capacity { at } else { at - capacity }
}

impl<B: AsRef<[u8]> + AsMut<[u8]>> Ring<B> {
    /// An empty ring on `storage`.
    #[must_use]
    pub(crate) fn new(storage: B) -> Self {
        let size = storage.as_ref().len();
        Self {
            storage,
            size,
            start: 0,
            len: 0,
        }
    }

    /// The capacity.
    #[inline]
    #[must_use]
    pub(crate) const fn capacity(&self) -> usize {
        self.size
    }

    /// The free room.
    #[inline]
    #[must_use]
    pub(crate) const fn room(&self) -> usize {
        self.size - self.len
    }

    /// An empty ring on the storage it has.
    pub(crate) fn reset(&mut self) {
        self.size = self.storage.as_ref().len();
        self.clear();
    }

    /// Empties the ring.
    #[inline]
    pub(crate) const fn clear(&mut self) {
        self.start = 0;
        self.len = 0;
    }

    /// Appends as much of `data` as fits. Answers the octets taken.
    #[inline]
    pub(crate) fn write(&mut self, data: &[u8]) -> usize {
        let capacity = self.storage.as_ref().len();
        if capacity == 0 {
            return 0;
        }
        let room = capacity - self.len;
        let count = if data.len() < room { data.len() } else { room };
        let at = wrap(self.start + self.len, capacity);
        let first = if count < capacity - at {
            count
        } else {
            capacity - at
        };
        self.storage.as_mut()[at..at + first].copy_from_slice(&data[..first]);
        if first < count {
            self.storage.as_mut()[..count - first].copy_from_slice(&data[first..count]);
        }
        self.len += count;
        count
    }

    /// Writes `data` into the free room `offset` octets past the held
    /// ones, without counting it as held. The room holds it.
    pub(crate) fn write_at(&mut self, offset: usize, data: &[u8]) {
        let capacity = self.storage.as_ref().len();
        let count = data.len();
        if count == 0 {
            return;
        }
        let at = wrap(self.start + self.len + offset, capacity);
        let first = if count < capacity - at {
            count
        } else {
            capacity - at
        };
        self.storage.as_mut()[at..at + first].copy_from_slice(&data[..first]);
        if first < count {
            self.storage.as_mut()[..count - first].copy_from_slice(&data[first..]);
        }
    }

    /// Counts `count` more octets past the held ones as held: octets
    /// written earlier by `write_at`.
    pub(crate) const fn extend(&mut self, count: usize) {
        let room = self.room();
        self.len += if count < room { count } else { room };
    }

    /// The first `count` octets, in the one or two runs they lie in. The
    /// ring holds them.
    #[inline]
    #[must_use]
    pub(crate) fn front(&self, count: usize) -> (&[u8], &[u8]) {
        let capacity = self.storage.as_ref().len();
        if count == 0 {
            return (&[], &[]);
        }
        let end = self.start + count;
        if end <= capacity {
            return (&self.storage.as_ref()[self.start..end], &[]);
        }
        (
            &self.storage.as_ref()[self.start..],
            &self.storage.as_ref()[..end - capacity],
        )
    }

    /// The `count` octets from `offset` past the first, in the one or two
    /// runs they lie in. The ring holds them.
    #[inline]
    #[must_use]
    pub(crate) fn run_at(&self, offset: usize, count: usize) -> (&[u8], &[u8]) {
        let capacity = self.storage.as_ref().len();
        if count == 0 {
            return (&[], &[]);
        }
        let at = wrap(self.start + offset, capacity);
        let end = at + count;
        if end <= capacity {
            return (&self.storage.as_ref()[at..end], &[]);
        }
        (
            &self.storage.as_ref()[at..],
            &self.storage.as_ref()[..end - capacity],
        )
    }

    /// Drops the first `count` octets, at most all.
    ///
    /// Preserves the base position of any unextended octets written past
    /// `start + len` via [`write_at`](Self::write_at). Callers that know no
    /// out-of-order octets lie past `start + len` may reset `start` to zero
    /// once `len == 0`.
    #[inline]
    pub(crate) const fn consume(&mut self, count: usize) {
        let taken = if count < self.len { count } else { self.len };
        self.len -= taken;
        if self.size > 0 {
            self.start = wrap(self.start + taken, self.size);
        }
    }

    /// The free room after the octets held, in the one or two runs it
    /// lies in: from the end of the octets to the end of the storage,
    /// then, when the room wraps, from the start of the storage. `None`
    /// when there is no room.
    #[inline]
    pub(crate) fn free_runs_mut(&mut self) -> Option<(&mut [u8], &mut [u8])> {
        let capacity = self.storage.as_ref().len();
        let room = capacity - self.len;
        if room == 0 {
            return None;
        }
        let at = wrap(self.start + self.len, capacity);
        let (head, tail) = self.storage.as_mut().split_at_mut(at);
        let after = capacity - at;
        if room <= after {
            let (first, _) = tail.split_at_mut(room);
            let (second, _) = head.split_at_mut(0);
            Some((first, second))
        } else {
            let (second, _) = head.split_at_mut(room - after);
            Some((tail, second))
        }
    }

    /// Speculatively copies `data` into the free room past `start + len`
    /// while folding it into `sum`, without advancing `len`.
    ///
    /// Used by speculative fused RX checksum verification: the caller checks
    /// `data.len() <= self.room()` and `early.len == 0` beforehand, and
    /// advances `self.len` only if the segment checksum verifies to zero.
    #[allow(
        clippy::inline_always,
        reason = "one caller, the header-predicted branch, which is inlined at two sites"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    #[cfg_attr(feature = "small", inline)]
    pub(crate) fn copy_into_free(&mut self, sum: &mut Internet, data: &[u8]) {
        let capacity = self.storage.as_ref().len();
        let count = data.len();
        if (capacity == 0) | (count == 0) {
            return;
        }
        let at = wrap(self.start + self.len, capacity);
        let first = if count < capacity - at {
            count
        } else {
            capacity - at
        };
        let _ = sum.copy(&data[..first], &mut self.storage.as_mut()[at..at + first]);
        if first < count {
            let _ = sum.copy(
                &data[first..count],
                &mut self.storage.as_mut()[..count - first],
            );
        }
    }

    /// Counts `count` octets written into the room in place as held.
    pub(crate) const fn commit(&mut self, count: usize) {
        let room = self.room();
        self.len += if count < room { count } else { room };
    }
}

#[cfg(test)]
mod tests {
    use super::Ring;

    #[test]
    fn consume_to_empty_preserves_early_write_at_offset() {
        let mut ring = Ring::new([0u8; 16]);
        assert_eq!(ring.write(b"abcd"), 4);
        // Out-of-order segment written 4 bytes past start + len.
        ring.write_at(4, b"ijkl");
        // Application drains all in-order bytes while early data waits.
        ring.consume(4);
        assert_eq!(ring.len, 0);
        // Missing gap arrives and joins the early run.
        assert_eq!(ring.write(b"efgh"), 4);
        ring.extend(4);
        assert_eq!(ring.run_at(0, 8), (&b"efghijkl"[..], &[][..]));
    }
}
