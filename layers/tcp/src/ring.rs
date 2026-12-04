//! A ring of octets on storage the caller gives once: the send buffer and
//! the receive buffer of a connection.

use fictionet_codec::checksum::Internet;

/// A ring of octets: `len` octets from `start`, wrapping at the storage's
/// end. The storage `B` is the caller's (an array, a boxed slice).
#[derive(Debug)]
pub struct Ring<B> {
    /// The storage, its length the ring's capacity.
    pub storage: B,
    /// Where the first octet lies.
    pub start: usize,
    /// How many octets the ring holds.
    pub len: usize,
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
    pub const fn new(storage: B) -> Self {
        Self {
            storage,
            start: 0,
            len: 0,
        }
    }

    /// The capacity.
    #[must_use]
    pub fn capacity(&self) -> usize {
        self.storage.as_ref().len()
    }

    /// The free room.
    #[must_use]
    pub fn room(&self) -> usize {
        self.storage.as_ref().len() - self.len
    }

    /// Empties the ring.
    pub const fn clear(&mut self) {
        self.start = 0;
        self.len = 0;
    }

    /// Appends as much of `data` as fits. Answers the octets taken.
    #[inline]
    pub fn write(&mut self, data: &[u8]) -> usize {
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
    pub fn write_at(&mut self, offset: usize, data: &[u8]) {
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
    pub fn extend(&mut self, count: usize) {
        let room = self.storage.as_ref().len() - self.len;
        self.len += if count < room { count } else { room };
    }

    /// Copies `count` octets from `offset` past the first into `out`, which
    /// is `count` long. The ring holds them.
    pub fn read_at(&self, offset: usize, out: &mut [u8]) {
        let capacity = self.storage.as_ref().len();
        let count = out.len();
        if count == 0 {
            return;
        }
        let at = wrap(self.start + offset, capacity);
        let first = if count < capacity - at {
            count
        } else {
            capacity - at
        };
        out[..first].copy_from_slice(&self.storage.as_ref()[at..at + first]);
        if first < count {
            out[first..].copy_from_slice(&self.storage.as_ref()[..count - first]);
        }
    }

    /// The first `count` octets, in the one or two runs they lie in. The
    /// ring holds them.
    #[inline]
    #[must_use]
    pub fn front(&self, count: usize) -> (&[u8], &[u8]) {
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
    pub fn run_at(&self, offset: usize, count: usize) -> (&[u8], &[u8]) {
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
    pub fn consume(&mut self, count: usize) {
        let capacity = self.storage.as_ref().len();
        let taken = if count < self.len { count } else { self.len };
        self.len -= taken;
        if capacity > 0 {
            self.start = wrap(self.start + taken, capacity);
        }
    }

    /// The room after the held octets, in the one or two runs it lies in,
    /// to be written in place and then committed (`commit`).
    pub fn free_mut(&mut self) -> &mut [u8] {
        let capacity = self.storage.as_ref().len();
        let at = if capacity == 0 {
            0
        } else {
            wrap(self.start + self.len, capacity)
        };
        let room = capacity - self.len;
        let end = if room < capacity - at {
            at + room
        } else {
            capacity
        };
        &mut self.storage.as_mut()[at..end]
    }

    /// The free room after the octets held, in the one or two runs it
    /// lies in: from the end of the octets to the end of the storage,
    /// then, when the room wraps, from the start of the storage. `None`
    /// when there is no room.
    #[inline]
    pub fn free_runs_mut(&mut self) -> Option<(&mut [u8], &mut [u8])> {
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
    #[inline]
    pub fn copy_into_free(&mut self, sum: &mut Internet, data: &[u8]) {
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
    pub fn commit(&mut self, count: usize) {
        let room = self.storage.as_ref().len() - self.len;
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
        let mut out = [0u8; 8];
        ring.read_at(0, &mut out);
        assert_eq!(&out, b"efghijkl");
    }
}
