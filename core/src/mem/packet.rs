//! Packet metadata and an account-charged chain of buffers.
//!
//! Headers and retained payloads can occupy separate buffers. The chain
//! grows while its account and the heap have room.

use fictionet_derive::Fork;

use super::{AccountId, Backing, Buffer, Mem, Table};
use crate::kind::Held;

/// Metadata and buffers in wire order. The chain's storage is charged to
/// the account chosen at construction, until it is freed.
#[derive(Debug, Fork)]
pub struct Packet<M> {
    /// What the layers know without reading the bytes.
    pub meta: M,
    #[fork]
    parts: Table<Buffer>,
}

impl<M: PartialEq> PartialEq for Packet<M> {
    fn eq(&self, other: &Self) -> bool {
        self.meta == other.meta
            && self.parts.account() == other.parts.account()
            && self.parts.charged() == other.parts.charged()
            && self.parts.as_slice() == other.parts.as_slice()
    }
}

impl<M: Eq> Eq for Packet<M> {}

impl<M> Packet<M> {
    /// An empty packet whose chain storage will be charged to `account`.
    pub fn new(meta: M, account: AccountId) -> Self {
        Self {
            meta,
            parts: Table::new(account),
        }
    }

    /// The buffers, first to last.
    pub fn parts(&self) -> impl DoubleEndedIterator<Item = &Buffer> + Clone {
        self.parts.as_slice().iter()
    }

    /// The buffers, first to last, to trim or write into their room.
    pub fn parts_mut(&mut self) -> impl DoubleEndedIterator<Item = &mut Buffer> {
        self.parts.as_mut_slice().iter_mut()
    }

    /// How many buffers it chains.
    pub fn count(&self) -> usize {
        self.parts.len()
    }

    /// The sum of its buffers' lengths.
    pub fn len(&self) -> usize {
        self.parts()
            .fold(0usize, |sum, part| sum.saturating_add(part.len()))
    }

    /// True when it has no bytes.
    pub fn is_empty(&self) -> bool {
        self.parts().all(Buffer::is_empty)
    }

    /// Adds a buffer in front. Hands it back when storage cannot grow.
    pub fn push_front<B: Backing>(
        &mut self,
        mem: &mut Mem<B>,
        buffer: Buffer,
    ) -> Result<(), Buffer> {
        self.parts.push(mem, buffer)?;
        self.parts.as_mut_slice().rotate_right(1);
        Ok(())
    }

    /// Adds a buffer at the end. Hands it back when storage cannot grow.
    pub fn push_back<B: Backing>(
        &mut self,
        mem: &mut Mem<B>,
        buffer: Buffer,
    ) -> Result<(), Buffer> {
        self.parts.push(mem, buffer)
    }

    /// Takes the first buffer.
    pub fn pop_front(&mut self) -> Option<Buffer> {
        let rotate = usize::from(!self.parts.is_empty());
        self.parts.as_mut_slice().rotate_left(rotate);
        self.parts.pop()
    }

    /// Takes the last buffer.
    pub fn pop_back(&mut self) -> Option<Buffer> {
        self.parts.pop()
    }

    /// Returns all buffers and the chain's storage charge, keeping metadata.
    pub fn free<B: Backing>(mut self, mem: &mut Mem<B>) -> M {
        while let Some(part) = self.parts.pop() {
            mem.free(part);
        }
        self.parts.free(mem);
        self.meta
    }
}

/// Every buffer moves to the recipient or none does. The chain's storage
/// remains charged to the account chosen at construction, like a table.
impl<M> Held for Packet<M> {
    fn hand<B: Backing>(&self, mem: &mut Mem<B>, to: AccountId) -> bool {
        if mem.account(to).is_none() {
            return false;
        }
        let Some(bytes) = self.parts().try_fold(0usize, |sum, part| {
            sum.checked_add(mem.record(part.record, part.life)?.span())
        }) else {
            return false;
        };
        // Check the final ledger before changing any buffer's holder.
        for part in self.parts() {
            if let Some(record) = mem.record(part.record, part.life) {
                mem.sub(record.account, record.span());
            }
        }
        let fits = mem.fits(to.index, bytes);
        for part in self.parts() {
            if let Some(record) = mem.record(part.record, part.life) {
                mem.add(record.account, record.span());
            }
        }
        if !fits {
            return false;
        }
        // Usage on the destination's ancestors only increases towards
        // the checked final ledger, so every individual shift fits.
        let moved = self.parts().all(|part| mem.shift(part, to));
        if moved {
            mem.serve();
        }
        moved
    }
}
