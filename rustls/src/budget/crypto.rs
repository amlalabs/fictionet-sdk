//! Storage admitted before a consuming cryptographic operation starts.

use alloc::boxed::Box;
use alloc::vec::Vec;
use core::marker::PhantomData;
use core::ops::{Deref, DerefMut};

use super::{BudgetHandle, Paid};
use crate::Error;

/// An operation's reservation. Providers take concrete layouts from it
/// before allocating; the resulting owners retain those payments.
pub struct CryptoRoom {
    paid: Paid,
    remaining: usize,
}

impl CryptoRoom {
    /// Opens an empty reservation. `None` explicitly selects an unbudgeted
    /// context; the provider's declared operation size is still enforced.
    pub fn new(budget: Option<BudgetHandle>) -> Self {
        Self {
            paid: Paid::open(&budget),
            remaining: 0,
        }
    }

    /// Admits enough unused storage for the next operation. Refusal does
    /// not change the reservation or run any part of the operation.
    pub fn reserve(&mut self, bytes: usize) -> bool {
        let more = bytes.saturating_sub(self.remaining);
        if !self.paid.grow_by(more) {
            return false;
        }
        self.remaining += more;
        true
    }

    /// Releases the unused part of an operation's reservation.
    pub fn release(&mut self) {
        self.paid.shrink_by(self.remaining);
        self.remaining = 0;
    }

    fn take(&mut self, bytes: usize) -> Result<Paid, Error> {
        if bytes > self.remaining {
            return Err(Error::BudgetExhausted);
        }
        self.remaining -= bytes;
        Ok(Paid(self.paid.split(bytes)))
    }

    fn reclaim(&mut self, paid: Paid, bytes: usize) {
        assert!(self.paid.absorb(paid.0));
        self.remaining = self
            .remaining
            .checked_add(bytes)
            .expect("operation room overflow");
    }

    /// Transfers payment for a concrete allocation before its value is
    /// constructed or erased behind a trait object.
    pub fn boxed<T>(&mut self) -> Result<BoxPayment<T>, Error> {
        Ok(BoxPayment {
            paid: self.take(size_of::<T>())?,
            value: PhantomData,
        })
    }

    /// Transfers payment for an output buffer of exactly `len` bytes.
    pub fn bytes(&mut self, len: usize) -> Result<BytePayment, Error> {
        Ok(BytePayment {
            paid: self.take(len)?,
            len,
        })
    }
}

/// Payment for one concrete box, obtained before provider work begins.
pub struct BoxPayment<T> {
    paid: Paid,
    value: PhantomData<T>,
}

impl<T> BoxPayment<T> {
    /// Allocates the admitted value.
    pub fn build(self, value: T) -> CryptoBox<T> {
        CryptoBox {
            inner: Box::new(value),
            paid: self.paid,
        }
    }
}

/// A box and its payment. The allocation is freed before its payment.
pub struct CryptoBox<T: ?Sized> {
    inner: Box<T>,
    paid: Paid,
}

impl<T: ?Sized> CryptoBox<T> {
    /// Erases a concrete type without replacing its allocation. `erase`
    /// must only coerce the supplied box to its trait-object type.
    pub fn erase<U: ?Sized>(self, erase: impl FnOnce(Box<T>) -> Box<U>) -> CryptoBox<U> {
        let Self { inner, paid } = self;
        CryptoBox {
            inner: erase(inner),
            paid,
        }
    }

    /// Frees a temporary allocation and restores its payment to the same
    /// operation. Later work can reuse it without asking the budget again.
    pub fn recycle(self, room: &mut CryptoRoom) {
        let Self { inner, paid } = self;
        let bytes = size_of_val(&*inner);
        drop(inner);
        room.reclaim(paid, bytes);
    }
}

impl<T: ?Sized> Deref for CryptoBox<T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.inner
    }
}

impl<T: ?Sized> DerefMut for CryptoBox<T> {
    fn deref_mut(&mut self) -> &mut T {
        &mut self.inner
    }
}

/// Payment for an output that may be allocated after its input is consumed.
pub struct BytePayment {
    paid: Paid,
    len: usize,
}

impl BytePayment {
    /// The capacity admitted for the output.
    pub fn len(&self) -> usize {
        self.len
    }

    /// Whether the admitted output is empty.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Allocates the already admitted output, initialized to zero.
    pub fn zeroed(self) -> CryptoBytes {
        CryptoBytes {
            bytes: alloc::vec![0; self.len],
            _paid: self.paid,
        }
    }

    /// Takes output from an audited provider. Its allocation must fit the
    /// capacity admitted before that provider was called.
    pub fn adopt(self, bytes: Vec<u8>) -> CryptoBytes {
        assert!(
            bytes.capacity() <= self.len,
            "provider exceeded its admitted output"
        );
        CryptoBytes {
            bytes,
            _paid: self.paid,
        }
    }

    /// Returns unused output or completed scratch payment to its operation.
    /// Any temporary allocation covered by it must have been freed first.
    pub fn recycle(self, room: &mut CryptoRoom) {
        room.reclaim(self.paid, self.len);
    }
}

/// Fixed-capacity cryptographic bytes with payment through deallocation.
pub struct CryptoBytes {
    bytes: Vec<u8>,
    _paid: Paid,
}

impl CryptoBytes {
    /// Shortens the output while retaining payment for its full capacity.
    pub fn truncate(&mut self, len: usize) {
        self.bytes.truncate(len);
    }
}

impl Deref for CryptoBytes {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        &self.bytes
    }
}

impl DerefMut for CryptoBytes {
    fn deref_mut(&mut self) -> &mut [u8] {
        &mut self.bytes
    }
}

#[cfg(kani)]
#[path = "../../../verification/tls/kani/crypto.rs"]
mod proofs;
