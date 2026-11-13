//! Storage admitted before a consuming cryptographic operation starts.

use alloc::boxed::Box;
use alloc::vec::Vec;
use core::marker::PhantomData;
use core::ops::{Deref, DerefMut};

use super::{BudgetHandle, Paid};
use crate::sync::Arc;
use crate::Error;

/// A provider requested more storage than its declared operation admits.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct InvalidCryptoBudget;

impl From<InvalidCryptoBudget> for Error {
    fn from(_: InvalidCryptoBudget) -> Self {
        Self::InvalidCryptoBudget
    }
}

impl core::fmt::Display for InvalidCryptoBudget {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("invalid cryptographic allocation bound")
    }
}

#[cfg(feature = "std")]
impl std::error::Error for InvalidCryptoBudget {}

/// An operation's reservation. Providers take concrete layouts from it
/// before allocating; the resulting owners retain those payments.
#[derive(fictionet_buf::Fork)]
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

    /// The budget this reservation is paid from.
    pub(crate) fn account(&self) -> super::Account {
        self.paid.0.as_ref().map(|charge| charge.budget.clone())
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

    /// The bytes more that [`reserve`](Self::reserve) would charge for an
    /// operation of `bytes`.
    pub(crate) fn more_for(&self, bytes: usize) -> usize {
        bytes.saturating_sub(self.remaining)
    }

    /// Checks a whole operation against its existing admission without
    /// charging, consuming or refunding any part of it.
    pub fn require(&self, bytes: usize) -> Result<(), InvalidCryptoBudget> {
        if bytes <= self.remaining {
            Ok(())
        } else {
            Err(InvalidCryptoBudget)
        }
    }

    /// Releases the unused part of an operation's reservation.
    pub fn release(&mut self) {
        self.paid.shrink_by(self.remaining);
        self.remaining = 0;
    }

    fn take(&mut self, bytes: usize) -> Result<Paid, InvalidCryptoBudget> {
        if bytes > self.remaining {
            return Err(InvalidCryptoBudget);
        }
        self.remaining -= bytes;
        Ok(Paid(self.paid.split(bytes)))
    }

    /// Takes in `paid` as `bytes` more of unused storage: a payment taken
    /// from this room and given back, or one charged with other room in a
    /// single charge, as [`reserve`](Self::reserve) would have charged it.
    pub(crate) fn reclaim(&mut self, paid: Paid, bytes: usize) {
        assert!(self.paid.absorb(paid.0));
        self.remaining = self
            .remaining
            .checked_add(bytes)
            .expect("operation room overflow");
    }

    /// Transfers payment for a concrete allocation before its value is
    /// constructed or erased behind a trait object.
    pub fn boxed<T>(&mut self) -> Result<BoxPayment<T>, InvalidCryptoBudget> {
        Ok(BoxPayment {
            paid: self.take(size_of::<T>())?,
            value: PhantomData,
        })
    }

    /// Transfers payment for an output buffer of exactly `len` bytes.
    pub fn bytes(&mut self, len: usize) -> Result<BytePayment, InvalidCryptoBudget> {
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

/// Unsizing a concrete provider type to the trait object rustls keeps it as.
///
/// Implemented only in this module, and only as the bare coercion, so
/// erasure cannot replace the allocation its payment covers. A provider
/// cannot supply its own body:
///
/// ```compile_fail
/// use rustls::budget::crypto::Erase;
/// use rustls::sign::Signer;
///
/// #[derive(Debug)]
/// struct Copying;
///
/// impl Erase<dyn Signer> for Copying {
///     fn erase_box(self: Box<Self>) -> Box<dyn Signer> {
///         unimplemented!()
///     }
/// }
/// ```
pub trait Erase<U: ?Sized>: sealed::Coercion<U> {
    #[doc(hidden)]
    fn erase_box(self: Box<Self>) -> Box<U>;
}

mod sealed {
    pub trait Coercion<U: ?Sized> {}
}

/// Each trait object a provider's concrete value may be erased to.
macro_rules! erasable {
    ($($object:path),* $(,)?) => {$(
        impl<T: $object + 'static> $crate::budget::crypto::sealed::Coercion<dyn $object> for T {}

        impl<T: $object + 'static> $crate::budget::crypto::Erase<dyn $object> for T {
            fn erase_box(self: ::alloc::boxed::Box<Self>) -> ::alloc::boxed::Box<dyn $object> {
                self
            }
        }
    )*};
}

erasable!(
    crate::crypto::hpke::HpkeSealer,
    crate::crypto::signer::Signer,
);

impl<T> CryptoBox<T> {
    /// Erases the concrete type behind a trait object, keeping the
    /// allocation and its payment.
    pub fn erase<U: ?Sized>(self) -> CryptoBox<U>
    where
        T: Erase<U>,
    {
        let Self { inner, paid } = self;
        CryptoBox {
            inner: inner.erase_box(),
            paid,
        }
    }
}

impl<T: ?Sized> CryptoBox<T> {
    /// Runs a consuming operation while retaining payment until the
    /// operation has destroyed the box, including its failure path.
    pub(crate) fn consume<R>(self, operation: impl FnOnce(Box<T>) -> R) -> R {
        let Self { inner, paid } = self;
        let result = operation(inner);
        drop(paid);
        result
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

/// A fork of a box is a box of its own holding a fork of the value. Its
/// payment is a fork of the original's (see [`Paid`]).
impl<T: fictionet_buf::Fork> fictionet_buf::Fork for CryptoBox<T> {
    fn fork(&self) -> Self {
        Self {
            inner: self.inner.fork(),
            paid: self.paid.fork(),
        }
    }
}

/// A chosen signer is fixed: its fork is the signer's own copy of itself
/// ([`Signer::fork`](crate::sign::Signer::fork)), paid as a fork pays.
impl fictionet_buf::Fork for CryptoBox<dyn crate::crypto::signer::Signer> {
    fn fork(&self) -> Self {
        Self {
            inner: crate::crypto::signer::Signer::fork(&*self.inner),
            paid: fictionet_buf::Fork::fork(&self.paid),
        }
    }
}

/// An HPKE context forks as its provider copies it
/// ([`HpkeSealer::fork`](crate::crypto::hpke::HpkeSealer::fork)), paid as a
/// fork pays.
impl fictionet_buf::Fork for CryptoBox<dyn crate::crypto::hpke::HpkeSealer> {
    fn fork(&self) -> Self {
        Self {
            inner: crate::crypto::hpke::HpkeSealer::fork(&*self.inner),
            paid: fictionet_buf::Fork::fork(&self.paid),
        }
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

/// A fork of an admitted output admits the same length, paid as a fork pays
/// (see [`Paid`]).
impl fictionet_buf::Fork for BytePayment {
    fn fork(&self) -> Self {
        Self {
            paid: self.paid.fork(),
            len: self.len,
        }
    }
}

impl BytePayment {
    /// Payment for `len` bytes moved out of a message's parse and keep room.
    pub(crate) fn retained(paid: Option<super::BufferCharge>, len: usize) -> Self {
        Self {
            paid: Paid(paid),
            len,
        }
    }

    /// The capacity admitted for the output.
    pub fn len(&self) -> usize {
        self.len
    }

    /// Whether the admitted output is empty.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Attaches this admission to a value whose heap backing it covers.
    /// Obtain the payment before constructing or copying the backing.
    pub fn value<T>(self, value: T) -> PaidValue<T> {
        PaidValue {
            value,
            paid: self.paid,
        }
    }

    /// Allocates the already admitted output, initialized to zero.
    pub fn zeroed(self) -> CryptoBytes {
        CryptoBytes {
            bytes: alloc::vec![0; self.len],
            _paid: self.paid,
        }
    }

    /// Takes output a provider allocated itself, while this payment was held.
    ///
    /// The capacity check runs after the allocation exists: it cannot stop
    /// an overrun, only refuse to keep one. An oversized output is freed
    /// before this payment is refunded, and the operation fails. Each
    /// adopting provider's bound is therefore established by replays at its
    /// largest input: the SDK's RSA signer (2048- and 4096-bit keys), the
    /// TLS 1.2 `ServerKeyExchange` signing input, and the ECH HPKE info,
    /// AAD and encoded inner hello. Prefer [`Self::zeroed`] wherever the
    /// provider can write into caller storage.
    pub fn adopt(self, bytes: Vec<u8>) -> Result<CryptoBytes, InvalidCryptoBudget> {
        if bytes.capacity() > self.len {
            drop(bytes);
            return Err(InvalidCryptoBudget);
        }
        Ok(CryptoBytes {
            bytes,
            _paid: self.paid,
        })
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

    pub(crate) fn into_parts(self) -> (Vec<u8>, Paid) {
        (self.bytes, self._paid)
    }
}

/// A fork of cryptographic bytes is a copy of them with the same capacity,
/// paid as a fork pays (see [`Paid`]).
impl fictionet_buf::Fork for CryptoBytes {
    fn fork(&self) -> Self {
        Self {
            bytes: self.bytes.fork(),
            _paid: self._paid.fork(),
        }
    }
}

impl core::fmt::Debug for CryptoBytes {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("CryptoBytes")
            .field("len", &self.bytes.len())
            .finish_non_exhaustive()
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

/// Admission for a signature output and an audited provider's temporary heap.
/// The output acquires its own owner before scratch payment can be reused.
pub struct SigningStorage {
    output: BytePayment,
    scratch: BytePayment,
}

impl SigningStorage {
    /// Transfers both payments before any provider allocation or entropy draw.
    pub fn new(
        room: &mut CryptoRoom,
        output: usize,
        scratch: usize,
    ) -> Result<Self, InvalidCryptoBudget> {
        let total = output.checked_add(scratch).ok_or(InvalidCryptoBudget)?;
        let mut paid = room.take(total)?;
        let output_paid = Paid(paid.split(output));
        Ok(Self {
            output: BytePayment {
                paid: output_paid,
                len: output,
            },
            scratch: BytePayment { paid, len: scratch },
        })
    }

    /// Runs the provider while keeping its scratch admitted. The callback must
    /// free scratch and attach the supplied payment to its output before return.
    pub fn run(
        self,
        room: &mut CryptoRoom,
        operation: impl FnOnce(BytePayment) -> Result<CryptoBytes, Error>,
    ) -> Result<CryptoBytes, Error> {
        let result = operation(self.output);
        self.scratch.recycle(room);
        result
    }
}

/// A typed value whose heap backing is freed before its payment.
/// Copying the backing requires a separate admission; this owner is not Clone.
pub struct PaidValue<T> {
    value: T,
    paid: Paid,
}

impl<T> PaidValue<T> {
    /// Moves already-parsed storage with its existing reservation.
    pub(crate) fn from_parsed(value: T, paid: Option<super::BufferCharge>) -> Self {
        Self {
            value,
            paid: Paid(paid),
        }
    }

    /// Transfers a value and its token to synchronous encoding code,
    /// which must free the value before dropping the token.
    pub(crate) fn into_parts(self) -> (T, Paid) {
        (self.value, self.paid)
    }

    /// Shares this value after admission for the entire concrete Arc allocation.
    /// Different budgets cannot be combined into one shared owner.
    pub fn share(mut self, allocation: BytePayment) -> Result<PaidShared<T>, Error> {
        if allocation.len < PaidShared::<T>::allocation_bytes()? {
            return Err(Error::InvalidCryptoBudget);
        }
        if !self.paid.absorb(allocation.paid.0) {
            return Err(Error::InvalidCryptoBudget);
        }
        Ok(PaidShared {
            value: Some(Arc::new(self)),
        })
    }
}

/// A fork of a paid value is a fork of the value, paid as a fork pays (see
/// [`Paid`]).
impl<T: fictionet_buf::Fork> fictionet_buf::Fork for PaidValue<T> {
    fn fork(&self) -> Self {
        Self {
            value: self.value.fork(),
            paid: self.paid.fork(),
        }
    }
}

impl<T> Deref for PaidValue<T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.value
    }
}

impl<T: core::fmt::Debug> core::fmt::Debug for PaidValue<T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        self.value.fmt(f)
    }
}

/// Shared access with payment through destruction of both the backing
/// and its reference counts. No weak reference or raw Arc can escape.
pub struct PaidShared<T> {
    value: Option<Arc<PaidValue<T>>>,
}

impl<T> PaidShared<T> {
    /// The concrete Arc allocation: both reference counts, alignment, the
    /// inline value and its reservation. Nested heap backing is separate.
    pub fn allocation_bytes() -> Result<usize, Error> {
        core::alloc::Layout::new::<[core::sync::atomic::AtomicUsize; 2]>()
            .extend(core::alloc::Layout::new::<PaidValue<T>>())
            .map(|(layout, _)| layout.pad_to_align().size())
            .map_err(|_| Error::InvalidCryptoBudget)
    }
}

impl<T> PaidShared<T> {
    /// The budget this value is paid from.
    pub(crate) fn account(&self) -> super::Account {
        self.value
            .as_ref()
            .and_then(|value| value.paid.0.as_ref())
            .map(|charge| charge.budget.clone())
    }

    /// Whether this value is paid from `account`.
    pub(crate) fn same_account(&self, account: &super::Account) -> bool {
        self.value
            .as_ref()
            .is_some_and(|value| value.paid.same_account(account))
    }
}

/// A fork of a shared value is a new allocation holding a fork of the value,
/// paid as a fork pays (see [`Paid`]): it charges nothing. Sharing the
/// original's allocation would keep the original's budget charged until the
/// last owner in either branch dropped it, so what one branch did would decide
/// what the other's budget has free.
impl<T: fictionet_buf::Fork> fictionet_buf::Fork for PaidShared<T> {
    fn fork(&self) -> Self {
        Self {
            value: self
                .value
                .as_ref()
                .map(|value| Arc::new(PaidValue::fork(value))),
        }
    }
}

impl<T> Clone for PaidShared<T> {
    fn clone(&self) -> Self {
        Self {
            value: self.value.clone(),
        }
    }
}

impl<T> Deref for PaidShared<T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.value.as_ref().expect("live shared value").value
    }
}

impl<T: core::fmt::Debug> core::fmt::Debug for PaidShared<T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        (**self).fmt(f)
    }
}

impl<T: PartialEq> PartialEq for PaidShared<T> {
    fn eq(&self, other: &Self) -> bool {
        **self == **other
    }
}

impl<T: Eq> Eq for PaidShared<T> {}

impl<T> Drop for PaidShared<T> {
    fn drop(&mut self) {
        if let Some(value) = self.value.take() {
            // Every strong owner uses into_inner. Concurrent final drops
            // extract the value exactly once, after freeing the Arc allocation.
            drop(Arc::into_inner(value));
        }
    }
}
