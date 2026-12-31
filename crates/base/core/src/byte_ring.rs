//! A first-in, first-out queue of octets.

/// Octets in the order they came, in memory that the caller gives once: `S` is
/// an array, a slice or a vector, and all of it is the queue's room.
#[derive(Clone, Debug)]
pub struct ByteRing<S> {
    bytes: S,
    /// Where the first octet lies: at the beginning while the ring is empty, so
    /// that a ring that is read as fast as it fills uses no more of its memory
    /// than it holds.
    head: usize,
    len: usize,
}

impl<S: AsRef<[u8]> + AsMut<[u8]>> ByteRing<S> {
    /// An empty ring in `bytes`.
    #[must_use]
    pub const fn new(bytes: S) -> Self {
        Self {
            bytes,
            head: 0,
            len: 0,
        }
    }

    /// The count of octets held.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Whether no octet is held.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Where the octet `index` places after the first lies.
    fn place(&self, index: usize) -> usize {
        let room = self.bytes.as_ref().len() - self.head;
        if index < room {
            self.head + index
        } else {
            index - room
        }
    }

    /// Adds `data` after the last octet; false, changing nothing, when it does
    /// not fit.
    pub fn push(&mut self, data: &[u8]) -> bool {
        let capacity = self.bytes.as_ref().len();
        if capacity - self.len < data.len() {
            return false;
        }
        if data.is_empty() {
            return true;
        }
        let at = self.place(self.len);
        let first = capacity - at;
        if data.len() <= first {
            self.bytes.as_mut()[at..at + data.len()].copy_from_slice(data);
        } else {
            self.bytes.as_mut()[at..capacity].copy_from_slice(&data[..first]);
            self.bytes.as_mut()[..data.len() - first].copy_from_slice(&data[first..]);
        }
        self.len += data.len();
        true
    }

    /// The octets from `index` places after the first that lie together: up to
    /// the last one or the end of the memory, whichever comes first.
    #[must_use]
    pub fn run(&self, index: usize) -> &[u8] {
        if index >= self.len {
            return &[];
        }
        let at = self.place(index);
        let left = self.len - index;
        let room = self.bytes.as_ref().len() - at;
        let end = if left < room { at + left } else { at + room };
        &self.bytes.as_ref()[at..end]
    }

    /// Moves the first octets into `out`, as many as are held and fit, and
    /// answers how many.
    pub fn read(&mut self, out: &mut [u8]) -> usize {
        let count = if self.len < out.len() {
            self.len
        } else {
            out.len()
        };
        let mut done = 0;
        while done < count {
            let run = self.run(done);
            let left = count - done;
            let part = if run.len() < left { run.len() } else { left };
            out[done..done + part].copy_from_slice(&run[..part]);
            done += part;
        }
        self.pop(count);
        count
    }

    /// Drops the first `count` octets, at most all of them.
    pub fn pop(&mut self, count: usize) {
        if count < self.len {
            self.head = self.place(count);
            self.len -= count;
        } else {
            self.keep(0);
        }
    }

    /// Drops every octet after the first `count`.
    pub const fn keep(&mut self, count: usize) {
        if count < self.len {
            self.len = count;
        }
        if self.len == 0 {
            self.head = 0;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::ByteRing;
    use alloc::collections::VecDeque;
    use alloc::vec::Vec;

    /// The ring against a queue, by random pushes, pops and cuts.
    #[test]
    fn first_in_first_out() {
        let mut ring = ByteRing::new([0u8; 37]);
        let mut model = VecDeque::new();
        let mut seed = 3u32;
        for round in 0..3000u32 {
            seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
            let count = (seed >> 16) as usize % 20;
            match (seed >> 9) % 8 {
                0..=3 => {
                    let data: Vec<u8> =
                        (0..count).map(|i| (round as usize * 3 + i) as u8).collect();
                    let fits = model.len() + count <= 37;
                    assert_eq!(ring.push(&data), fits);
                    if fits {
                        model.extend(data);
                    }
                }
                4 | 5 => {
                    ring.pop(count);
                    model.drain(..count.min(model.len()));
                }
                6 => {
                    let mut out = [0; 20];
                    let read = ring.read(&mut out[..count]);
                    assert_eq!(read, count.min(model.len()));
                    assert!(model.drain(..read).eq(out[..read].iter().copied()));
                }
                _ => {
                    ring.keep(count);
                    model.truncate(count);
                }
            }
            assert_eq!(ring.len(), model.len());
            let mut held = Vec::new();
            while held.len() < model.len() {
                let before = held.len();
                held.extend_from_slice(ring.run(before));
                assert!(held.len() > before);
            }
            assert_eq!(model, held);
        }
    }

    #[test]
    fn an_empty_ring_starts_again_at_the_beginning_of_its_memory() {
        let mut ring = ByteRing::new([0u8; 8]);
        for data in [b"abc", b"def", b"ghi", b"jkl"] {
            assert!(ring.push(data));
            assert_eq!(ring.run(0), data);
            ring.pop(data.len());
        }
        assert_eq!(&ring.bytes, b"jkl\0\0\0\0\0");
    }
}
