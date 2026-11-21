//! The packet buffers the stack's engines pass between them.
//!
//! The engines move packets by handle and never copy a packet they only
//! pass on, so a buffer here is a shared handle to fixed storage: an
//! `Rc<[u8]>` and the range of it the handle shows. Narrowing a handle
//! copies nothing. When the last handle to some storage goes, the storage
//! goes back to this thread's free list for its size, and the next buffer of
//! that size takes it. [`crate::iface::Interface::new`] fills the free lists,
//! so a running interface takes every buffer from them and allocates
//! nothing; [`allocations`] counts the storage made since the thread
//! started, so a test can check that.
//!
//! The IP engine asks for buffers through a function with no receiver
//! (`fictionet_engine_ip::Buffer::draft`), which is why the free lists are
//! the thread's and not the interface's.

use std::cell::RefCell;
use std::rc::Rc;

use fictionet_engine_ip::Buffer;

/// The storage sizes kept, smallest first. A buffer takes storage of the
/// first size that holds it.
const SIZES: [usize; 4] = [256, 2048, 16_640, 65_792];

/// The most free storages kept of each size; one more given back is freed.
const KEEP: usize = 4096;

/// How many storages of each size [`prefill`] puts on the free lists.
const PREFILL: [usize; 4] = [256, 512, 64, 8];

/// The octets a TCP or UDP buffer leaves free before its text, so the
/// header can be written in front of it without a copy: the longest TCP
/// header.
pub const HEAD: usize = 60;

struct Free {
    lists: [Vec<Rc<[u8]>>; 4],
    allocations: u64,
}

thread_local! {
    static FREE: RefCell<Free> = RefCell::new(Free {
        lists: core::array::from_fn(|_| Vec::with_capacity(KEEP)),
        allocations: 0,
    });
}

/// How many storages this thread has made, kept sizes and others.
#[must_use]
pub fn allocations() -> u64 {
    FREE.with_borrow(|free| free.allocations)
}

/// Puts storage of every kept size on this thread's free lists, up to the
/// counts a running interface needs.
pub fn prefill() {
    FREE.with_borrow_mut(|free| {
        for (at, size) in SIZES.iter().enumerate() {
            while free.lists[at].len() < PREFILL[at] {
                free.lists[at].push(Rc::from(vec![0u8; *size]));
            }
        }
    });
}

/// Storage of at least `len` octets, unshared.
fn storage(len: usize) -> Rc<[u8]> {
    FREE.with_borrow_mut(|free| {
        let Some(at) = SIZES.iter().position(|size| *size >= len) else {
            free.allocations += 1;
            return Rc::from(vec![0u8; len]);
        };
        if let Some(found) = free.lists[at].pop() {
            return found;
        }
        free.allocations += 1;
        Rc::from(vec![0u8; SIZES[at]])
    })
}

/// Gives storage whose last handle has gone back to its free list.
fn recycle(storage: Rc<[u8]>) {
    let _ = FREE.try_with(|free| {
        if let Ok(mut free) = free.try_borrow_mut()
            && let Some(at) = SIZES.iter().position(|size| *size == storage.len())
            && free.lists[at].len() < KEEP
        {
            free.lists[at].push(storage);
        }
    });
}

/// A handle to a range of pooled storage.
pub struct Buf {
    data: Option<Rc<[u8]>>,
    start: usize,
    end: usize,
}

impl Buf {
    /// `len` octets, unshared, with `head` free octets before them. The
    /// octets are not cleared.
    #[must_use]
    pub fn take(len: usize, head: usize) -> Self {
        Self {
            data: Some(storage(head + len)),
            start: head,
            end: head + len,
        }
    }

    /// `len` zero octets, unshared.
    #[must_use]
    pub fn zeroed(len: usize) -> Self {
        let mut buf = Self::take(len, 0);
        buf.as_mut().fill(0);
        buf
    }

    /// A copy of `bytes`, with `head` free octets before them.
    #[must_use]
    pub fn copy_of(bytes: &[u8], head: usize) -> Self {
        let mut buf = Self::take(bytes.len(), head);
        buf.as_mut().copy_from_slice(bytes);
        buf
    }

    /// A buffer that shows nothing and holds no storage.
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            data: None,
            start: 0,
            end: 0,
        }
    }

    /// The octets it shows.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.end - self.start
    }

    /// Whether it shows none.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.end == self.start
    }

    /// The same storage, showing the octets from `start` up to `end` of the
    /// ones this shows, cut to them. Nothing is copied.
    #[must_use]
    pub fn part(&self, start: usize, end: usize) -> Self {
        let end = end.min(self.len());
        let start = start.min(end);
        Self {
            data: self.data.clone(),
            start: self.start + start,
            end: self.start + end,
        }
    }

    /// Shows `n` more octets before the ones it shows, when it holds its
    /// storage alone and the storage has them. Says whether it does.
    pub fn grow_front(&mut self, n: usize) -> bool {
        let unshared = match &mut self.data {
            Some(data) => Rc::get_mut(data).is_some(),
            None => false,
        };
        if unshared && self.start >= n {
            self.start -= n;
            true
        } else {
            false
        }
    }
}

/// A packet the UDP engine reads and narrows: `part` keeps the storage and
/// shows the octets from `start` to `end`.
impl fictionet_core::pool::Packet for Buf {
    fn part(self, start: usize, end: usize) -> Option<Self> {
        if start > end || end > self.len() {
            return None;
        }
        Some(Self {
            start: self.start + start,
            end: self.start + end,
            data: self.data.clone(),
        })
    }
}

/// The packets a UDP engine writes its sends into, with room in front for
/// the IP header.
#[derive(Debug, Clone, Copy, Default)]
pub struct Packets;

impl fictionet_core::pool::Packets for Packets {
    type Packet = Buf;
    fn take(&mut self, len: usize) -> Option<Buf> {
        Some(Buf::take(len, HEAD))
    }
}

impl Clone for Buf {
    /// A second handle to the same octets.
    fn clone(&self) -> Self {
        Self {
            data: self.data.clone(),
            start: self.start,
            end: self.end,
        }
    }
}

impl Drop for Buf {
    fn drop(&mut self) {
        if let Some(data) = self.data.take()
            && Rc::strong_count(&data) == 1
        {
            recycle(data);
        }
    }
}

impl AsRef<[u8]> for Buf {
    fn as_ref(&self) -> &[u8] {
        match &self.data {
            Some(data) => &data[self.start..self.end],
            None => &[],
        }
    }
}

impl AsMut<[u8]> for Buf {
    /// The octets it shows, when it holds its storage alone. A shared
    /// buffer shows no octets to write: the engines write only buffers
    /// they were given unshared.
    fn as_mut(&mut self) -> &mut [u8] {
        match &mut self.data {
            Some(data) => match Rc::get_mut(data) {
                Some(octets) => &mut octets[self.start..self.end],
                None => &mut [],
            },
            None => &mut [],
        }
    }
}

impl core::fmt::Debug for Buf {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Buf").field("len", &self.len()).finish()
    }
}

/// The IP engine's drafts: zeroed, unshared buffers it fills in place.
impl Buffer for Buf {
    type Draft = Self;

    fn draft(len: usize) -> Self {
        Self::zeroed(len)
    }

    fn write(draft: &mut Self, at: usize, bytes: &[u8]) {
        let octets = draft.as_mut();
        let end = (at + bytes.len()).min(octets.len());
        if at < end {
            octets[at..end].copy_from_slice(&bytes[..end - at]);
        }
    }

    fn seal(draft: Self) -> Self {
        draft
    }
}
