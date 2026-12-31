//! Each stream's received content (RFC 9113 sections 5.2 and 6.1), in an arena
//! of fixed chunks allocated once, at setup.
//!
//! Each stream delivers its own prefix at its own pace, so its content is a
//! chain of chunks with a start offset, and a freed chunk serves any stream.

#[cfg(test)]
use alloc::vec;
use alloc::vec::Vec;

/// Octets per arena chunk.
pub const CHUNK: usize = 256;

/// No chunk: the end of a chain.
const NONE: usize = usize::MAX;

/// Fixed chunks of octets allocated once; `next` links each chunk to the
/// next one of its chain, and the unused chunks form one free chain.
#[derive(Clone)]
pub(crate) struct Arena {
    #[cfg(test)]
    bytes: Vec<u8>,
    next: Vec<usize>,
    free_head: usize,
    free: usize,
}

/// One stream's content: `len` octets starting `start` octets into the
/// chunk `first`, continuing through the chain to the chunk `last`. An
/// empty one holds no chunk.
#[derive(Clone, Copy)]
pub(crate) struct Octets {
    first: usize,
    last: usize,
    start: usize,
    len: usize,
}

impl Octets {
    pub(crate) const fn empty() -> Octets {
        Octets {
            first: NONE,
            last: NONE,
            start: 0,
            len: 0,
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.len
    }

    /// The chunks the content holds.
    fn chunks(&self) -> usize {
        if self.len == 0 {
            0
        } else {
            (self.start + self.len + CHUNK - 1) / CHUNK
        }
    }
}

impl Arena {
    /// `chunks` free chunks.
    pub(crate) fn with_chunks(chunks: usize) -> Arena {
        let mut next = Vec::with_capacity(chunks);
        let mut at = 0;
        while at < chunks {
            if at + 1 < chunks {
                next.push(at + 1);
            } else {
                next.push(NONE);
            }
            at += 1;
        }
        Arena {
            #[cfg(test)]
            bytes: vec![0; chunks * CHUNK],
            next,
            free_head: if chunks == 0 { NONE } else { 0 },
            free: chunks,
        }
    }

    /// The chunks no content holds.
    pub(crate) fn free(&self) -> usize {
        self.free
    }

    /// Takes the first free chunk; the caller has checked one is free.
    #[cfg(test)]
    fn take(&mut self) -> usize {
        let chunk = self.free_head;
        self.free_head = self.next[chunk];
        self.next[chunk] = NONE;
        self.free -= 1;
        chunk
    }

    /// Appends `data` to `content`; false, changing nothing, when the free
    /// chunks cannot hold it.
    #[cfg(test)]
    pub(crate) fn append(&mut self, content: &mut Octets, data: &[u8]) -> bool {
        if data.len() == 0 {
            return true;
        }
        let end = content.start + content.len;
        let room = if content.len == 0 {
            0
        } else {
            content.chunks() * CHUNK - end
        };
        let rest = if data.len() <= room {
            0
        } else {
            data.len() - room
        };
        if self.free < (rest + CHUNK - 1) / CHUNK {
            return false;
        }
        let mut from = 0;
        if room > 0 {
            let at = content.last * CHUNK + end % CHUNK;
            let part = if data.len() < room { data.len() } else { room };
            self.bytes[at..at + part].copy_from_slice(&data[..part]);
            content.len += part;
            from = part;
        }
        while from < data.len() {
            let chunk = self.take();
            if content.len == 0 {
                content.first = chunk;
                content.start = 0;
            } else {
                self.next[content.last] = chunk;
            }
            content.last = chunk;
            let left = data.len() - from;
            let part = if left < CHUNK { left } else { CHUNK };
            let at = chunk * CHUNK;
            self.bytes[at..at + part].copy_from_slice(&data[from..from + part]);
            content.len += part;
            from += part;
        }
        true
    }

    /// Drops the first `count` octets of `content`, at most all of them,
    /// freeing every chunk they emptied.
    #[cfg(test)]
    pub(crate) fn drop_front(&mut self, content: &mut Octets, count: usize) {
        if count >= content.len {
            self.clear(content);
            return;
        }
        content.start += count;
        content.len -= count;
        while content.start >= CHUNK {
            let chunk = content.first;
            content.first = self.next[chunk];
            self.next[chunk] = self.free_head;
            self.free_head = chunk;
            self.free += 1;
            content.start -= CHUNK;
        }
    }

    /// Frees every chunk of `content`, which becomes empty.
    pub(crate) fn clear(&mut self, content: &mut Octets) {
        if content.len == 0 {
            return;
        }
        self.next[content.last] = self.free_head;
        self.free_head = content.first;
        self.free += content.chunks();
        *content = Octets::empty();
    }

    /// The octet `index` places into `content`.
    #[cfg(test)]
    pub(crate) fn get(&self, content: &Octets, index: usize) -> Option<u8> {
        if index >= content.len {
            return None;
        }
        let mut offset = content.start + index;
        let mut chunk = content.first;
        while offset >= CHUNK {
            chunk = self.next[chunk];
            offset -= CHUNK;
        }
        Some(self.bytes[chunk * CHUNK + offset])
    }
}
