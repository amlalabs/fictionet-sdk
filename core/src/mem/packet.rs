//! Packet metadata and a chain of buffers.
//!
//! Headers and retained payloads can occupy separate buffers, and one
//! segment may span several. The chain has no fixed length: it grows
//! while the account that holds it has room.

use fictionet_derive::Fork;

use super::{AccountId, Buffer, Mem, Table};
use crate::kind::Held;

/// Metadata and buffers in wire order.
///
/// The chain's storage is a holding like its buffers. It is first charged
/// to the account that holds the first buffer pushed, and it moves with
/// the buffers when the packet is handed over, so whoever holds the
/// packet pays for all of it.
#[derive(Debug, Fork)]
pub struct Packet<M> {
    /// What the layers know without reading the bytes.
    pub meta: M,
    /// The chain, once a buffer was pushed.
    #[fork]
    parts: Option<Table<Buffer>>,
}

impl<M: PartialEq> PartialEq for Packet<M> {
    fn eq(&self, other: &Self) -> bool {
        self.meta == other.meta
            && self.chain() == other.chain()
            && self.store_id() == other.store_id()
    }
}

impl<M: Eq> Eq for Packet<M> {}

impl<M> Packet<M> {
    /// An empty packet. It holds nothing and is charged nothing.
    pub fn new(meta: M) -> Self {
        Self { meta, parts: None }
    }

    /// The buffers, first to last.
    #[inline]
    fn chain(&self) -> &[Buffer] {
        match &self.parts {
            Some(parts) => parts.as_slice(),
            None => &[],
        }
    }

    /// The record and life of the chain's storage.
    fn store_id(&self) -> Option<(u32, u32)> {
        let store = self.parts.as_ref()?.store()?;
        Some((store.record, store.life))
    }

    /// The buffers, first to last.
    pub fn parts(&self) -> core::slice::Iter<'_, Buffer> {
        self.chain().iter()
    }

    /// The buffers, first to last, to trim or write into their room.
    pub fn parts_mut(&mut self) -> core::slice::IterMut<'_, Buffer> {
        let chain: &mut [Buffer] = match &mut self.parts {
            Some(parts) => parts.as_mut_slice(),
            None => Default::default(),
        };
        chain.iter_mut()
    }

    /// How many buffers it chains.
    pub fn count(&self) -> usize {
        self.chain().len()
    }

    /// The sum of its buffers' lengths.
    pub fn len(&self) -> usize {
        let chain = self.chain();
        let (mut sum, mut at) = (0usize, 0usize);
        while let Some(part) = chain.get(at) {
            sum = sum.saturating_add(part.len());
            at = at.saturating_add(1);
        }
        sum
    }

    /// True when it has no bytes.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The bytes the packet's holder is charged for the chain's storage.
    pub fn charged(&self) -> usize {
        match &self.parts {
            Some(parts) => parts.charged(),
            None => 0,
        }
    }

    /// Adds a buffer in front. Hands it back when the chain cannot grow,
    /// or when the buffer was given back.
    pub fn push_front(&mut self, mem: &mut Mem, buffer: Buffer) -> Result<(), Buffer> {
        self.push_back(mem, buffer)?;
        if let Some(parts) = &mut self.parts {
            parts.as_mut_slice().rotate_right(1);
        }
        Ok(())
    }

    /// Adds a buffer at the end. Hands it back when the chain cannot
    /// grow, or when the buffer was given back.
    pub fn push_back(&mut self, mem: &mut Mem, buffer: Buffer) -> Result<(), Buffer> {
        if self.parts.is_none() {
            match mem.holder(&buffer) {
                Some(account) => self.parts = Some(Table::new(account)),
                None => return Err(buffer),
            }
        }
        match &mut self.parts {
            Some(parts) => parts.push(mem, buffer),
            None => Err(buffer),
        }
    }

    /// Takes the first buffer.
    pub fn pop_front(&mut self) -> Option<Buffer> {
        let parts = self.parts.as_mut()?;
        if !parts.is_empty() {
            parts.as_mut_slice().rotate_left(1);
        }
        parts.pop()
    }

    /// Takes the last buffer.
    pub fn pop_back(&mut self) -> Option<Buffer> {
        self.parts.as_mut()?.pop()
    }

    /// Gives back all buffers and the chain's storage, keeping metadata.
    pub fn free(self, mem: &mut Mem) -> M {
        if let Some(mut parts) = self.parts {
            while let Some(part) = parts.pop() {
                mem.free(part);
            }
            parts.free(mem);
        }
        self.meta
    }

    /// Moves every buffer and the chain's storage to `to`, or nothing.
    /// False, with nothing changed, when `to` has no room for all of it
    /// or a buffer was given back.
    pub fn hand(&self, mem: &mut Mem, to: AccountId) -> bool {
        let (chain, store) = match &self.parts {
            Some(parts) => (parts.as_slice(), parts.store()),
            None => (&[][..], None),
        };
        mem.hand_all(chain, store, to)
    }
}

/// The packet moves whole: [`Packet::hand`].
impl<M> Held for Packet<M> {
    fn hand(&self, mem: &mut Mem, to: AccountId) -> bool {
        Packet::hand(self, mem, to)
    }
}
