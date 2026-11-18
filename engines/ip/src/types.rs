//! Values the engine takes and gives, and the fixed-capacity containers that
//! hold them. Every container is allocated with the engine and never grows.

use fictionet_codec::parse::Span;

/// An IPv4 address (32 bits) or an IPv6 address (128 bits), most significant
/// bit first: the octets on the wire, read big-endian.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Address {
    V4(u32),
    V6(u128),
}

impl Address {
    pub fn is_v6(&self) -> bool {
        match self {
            Address::V4(_) => false,
            Address::V6(_) => true,
        }
    }

    /// The same family and value. Written out so that it translates without
    /// the standard library's derived comparison.
    pub fn same(&self, other: &Address) -> bool {
        match (self, other) {
            (Address::V4(a), Address::V4(b)) => *a == *b,
            (Address::V6(a), Address::V6(b)) => *a == *b,
            (Address::V4(_), Address::V6(_)) => false,
            (Address::V6(_), Address::V4(_)) => false,
        }
    }

    /// The octets the address takes in a header.
    pub fn octets(&self) -> u64 {
        match self {
            Address::V4(_) => 4,
            Address::V6(_) => 16,
        }
    }
}

/// How a frame was addressed at the link layer (RFC 1812 3.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LinkCast {
    Unicast,
    Multicast,
    Broadcast,
}

/// An owned range of a buffer: `span` inside `buf`. The engine keeps the
/// buffer it was given and hands out ranges of it; nothing is copied.
#[derive(Clone, Debug)]
pub struct Held<B> {
    pub buf: B,
    pub span: Span,
}

impl<B: AsRef<[u8]>> Held<B> {
    /// The bytes of the range, or none when the range is not inside the
    /// buffer (the engine never makes such a range).
    pub fn bytes(&self) -> &[u8] {
        let all = self.buf.as_ref();
        if self.span.start <= self.span.end {
            if self.span.end <= all.len() {
                return &all[self.span.start..self.span.end];
            }
        }
        &[]
    }

    /// The count of octets in the range.
    pub fn len(&self) -> u64 {
        if self.span.start <= self.span.end {
            (self.span.end - self.span.start) as u64
        } else {
            0
        }
    }

    pub fn is_empty(&self) -> bool {
        self.span.end <= self.span.start
    }
}

/// At most `N` items in the order they were added. Removing an item keeps
/// the order of the others. Used for the small keyed tables of the engine.
pub struct Rows<T, const N: usize> {
    rows: [Option<T>; N],
    len: usize,
}

impl<T, const N: usize> Rows<T, N> {
    pub fn new() -> Self {
        Self {
            rows: core::array::from_fn(|_| None),
            len: 0,
        }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn is_full(&self) -> bool {
        self.len >= N
    }

    /// The item at `at`, counted from the oldest.
    pub fn get(&self, at: usize) -> Option<&T> {
        if at >= self.len {
            return None;
        }
        if at >= N {
            return None;
        }
        match &self.rows[at] {
            Some(item) => Some(item),
            None => None,
        }
    }

    pub fn get_mut(&mut self, at: usize) -> Option<&mut T> {
        if at >= self.len {
            return None;
        }
        if at >= N {
            return None;
        }
        match &mut self.rows[at] {
            Some(item) => Some(item),
            None => None,
        }
    }

    /// Adds `item` after the newest, or hands it back when full.
    pub fn push(&mut self, item: T) -> Result<(), T> {
        if self.len >= N {
            return Err(item);
        }
        self.rows[self.len] = Some(item);
        self.len += 1;
        Ok(())
    }

    /// Replaces the item at `at`. Returns whether there was one.
    pub fn set(&mut self, at: usize, item: T) -> bool {
        if at >= self.len {
            return false;
        }
        if at >= N {
            return false;
        }
        self.rows[at] = Some(item);
        true
    }

    /// Moves the item at `at` after all the others, keeping their order.
    pub fn move_to_end(&mut self, at: usize) -> bool {
        if at >= self.len {
            return false;
        }
        if self.len > N {
            return false;
        }
        let item = self.rows[at].take();
        let mut i = at;
        while i + 1 < self.len {
            let next = self.rows[i + 1].take();
            self.rows[i] = next;
            i += 1;
        }
        self.rows[self.len - 1] = item;
        true
    }

    /// Takes the item at `at` out; the later items move down by one.
    pub fn remove(&mut self, at: usize) -> Option<T> {
        if at >= self.len {
            return None;
        }
        if self.len > N {
            return None;
        }
        let item = self.rows[at].take();
        let mut i = at;
        while i + 1 < self.len {
            let next = self.rows[i + 1].take();
            self.rows[i] = next;
            i += 1;
        }
        self.len -= 1;
        item
    }
}

impl<T, const N: usize> Default for Rows<T, N> {
    fn default() -> Self {
        Self::new()
    }
}

/// At most `N` items, oldest first, in a ring. The oldest can be read
/// without taking it, which a deadline queue needs.
pub struct Fifo<T, const N: usize> {
    slots: [Option<T>; N],
    head: usize,
    len: usize,
}

impl<T, const N: usize> Fifo<T, N> {
    pub fn new() -> Self {
        Self {
            slots: core::array::from_fn(|_| None),
            head: 0,
            len: 0,
        }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn is_full(&self) -> bool {
        self.len >= N
    }

    /// The slot of the item `k` places after the oldest.
    fn slot(&self, k: usize) -> usize {
        let room = N - self.head;
        if k < room { self.head + k } else { k - room }
    }

    /// The item `k` places after the oldest.
    pub fn get(&self, k: usize) -> Option<&T> {
        if k >= self.len {
            return None;
        }
        if self.head >= N {
            return None;
        }
        let at = self.slot(k);
        if at >= N {
            return None;
        }
        match &self.slots[at] {
            Some(item) => Some(item),
            None => None,
        }
    }

    pub fn push(&mut self, item: T) -> Result<(), T> {
        if self.len >= N {
            return Err(item);
        }
        if self.head >= N {
            return Err(item);
        }
        let at = self.slot(self.len);
        if at >= N {
            return Err(item);
        }
        self.slots[at] = Some(item);
        self.len += 1;
        Ok(())
    }

    pub fn pop(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        if self.head >= N {
            return None;
        }
        let item = self.slots[self.head].take();
        self.head += 1;
        if self.head >= N {
            self.head = 0;
        }
        self.len -= 1;
        item
    }
}

impl<T, const N: usize> Default for Fifo<T, N> {
    fn default() -> Self {
        Self::new()
    }
}
