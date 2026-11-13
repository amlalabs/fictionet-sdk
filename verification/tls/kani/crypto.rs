//! Concrete storage ownership, independent of cryptographic arithmetic.
//! Runtime replays exercise the real provider implementations.

use alloc::boxed::Box;
use core::sync::atomic::{AtomicUsize, Ordering};

use super::*;
use crate::budget::BufferBudget;
use crate::counting::{counted_proof, measure, so_far};
use crate::crypto::exchange::fakes::FakeExchange;
use crate::crypto::{ActiveExchange, SharedSecret};
use crate::sync::Arc;

struct Room {
    used: AtomicUsize,
    limit: usize,
}

impl BufferBudget for Room {
    fn take(&self, bytes: usize) -> bool {
        let used = self.used.load(Ordering::Relaxed);
        if bytes > self.limit - used {
            return false;
        }
        self.used.store(used + bytes, Ordering::Relaxed);
        true
    }

    fn give_back(&self, bytes: usize) {
        let after = self.used.fetch_sub(bytes, Ordering::Relaxed) - bytes;
        assert!(so_far().live <= after);
    }
}

trait Value {
    fn bytes(&self) -> &[u8];
}

erasable!(Value);

struct Concrete([u8; 8], crate::NamedGroup);

impl Value for Concrete {
    fn bytes(&self) -> &[u8] {
        &self.0
    }
}

counted_proof! {
    #[kani::unwind(10)]
    fn concrete_crypto_admission_and_recycling_keep_storage_paid() {
        let fits: bool = kani::any();
        let size = size_of::<Concrete>();
        let room = Arc::new(Room { used: AtomicUsize::new(0), limit: size - usize::from(!fits) });
        let handle = BudgetHandle::from_shared(room.clone());
        let input: [u8; 8] = kani::any();
        let ((), cost) = measure(|| {
            let mut operation = CryptoRoom::new(Some(handle.clone()));
            assert_eq!(operation.reserve(size), fits);
            if fits {
                let value = operation.boxed::<Concrete>().unwrap().build(Concrete(input, crate::NamedGroup::X25519))
                    .erase::<dyn Value>();
                assert_eq!(value.bytes(), input);
                assert_eq!(so_far().live, size);
                value.recycle(&mut operation);
                assert_eq!(so_far().live, 0);
                assert_eq!(room.used.load(Ordering::Relaxed), size);
                let value = operation.boxed::<Concrete>().unwrap().build(Concrete(input, crate::NamedGroup::X25519));
                drop(operation);
                assert_eq!(room.used.load(Ordering::Relaxed), size);
                drop(value);
            }
            assert_eq!(room.used.load(Ordering::Relaxed), 0);
            assert_eq!(so_far().live, 0);
        });
        assert_eq!(cost.peak, if fits { size } else { 0 });
        assert_eq!(cost.requested, if fits { 2 * size } else { 0 });
        core::mem::forget((handle, room));
    }
}

/// The exchange below is the fake one, so completing a real group's never
/// runs. Its arithmetic is no part of what this proves, so it is stubbed
/// with this, which fails the proof if it is ever reached.
fn no_group_exchange(
    _: crate::crypto::ring::kx::KeyExchange,
    _: &[u8],
    _: BytePayment,
) -> Result<SharedSecret, Error> {
    unreachable!("the harness completes only its fake exchange")
}

counted_proof! {
    #[kani::unwind(10)]
    #[kani::stub(crate::crypto::ring::kx::KeyExchange::complete_value, no_group_exchange)]
    fn exchange_output_outlives_its_consumed_owner_and_refunds_after_free() {
        let size = size_of::<crate::crypto::KeyExchange>();
        let room = Arc::new(Room { used: AtomicUsize::new(0), limit: size + 8 });
        let handle = BudgetHandle::from_shared(room.clone());
        let input: [u8; 8] = kani::any();
        let peer: [u8; 1] = kani::any();
        let ((), cost) = measure(|| {
            let mut operation = CryptoRoom::new(Some(handle.clone()));
            assert!(operation.reserve(size + 8));
            let object = operation.boxed::<crate::crypto::KeyExchange>().unwrap().build(
                FakeExchange { secret: input, public: &[], group: crate::NamedGroup::X25519 }.into(),
            );
            let exchange = ActiveExchange::new(object, operation.bytes(8).unwrap());
            drop(operation);
            assert_eq!(room.used.load(Ordering::Relaxed), size + 8);
            let result = exchange.complete(&peer);
            assert_eq!(result.is_ok(), peer[0] != 0);
            if let Ok(secret) = &result {
                assert_eq!(secret.secret_bytes(), input);
                assert_eq!(room.used.load(Ordering::Relaxed), 8);
                assert_eq!(so_far().live, 8);
            } else {
                assert_eq!(room.used.load(Ordering::Relaxed), 0);
            }
            drop(result);
            assert_eq!(room.used.load(Ordering::Relaxed), 0);
            assert_eq!(so_far().live, 0);
        });
        assert_eq!(cost.peak, size + if peer[0] != 0 { 8 } else { 0 });
        assert_eq!(cost.requested, size + if peer[0] != 0 { 8 } else { 0 });
        core::mem::forget((handle, room));
    }
}

counted_proof! {
    #[kani::unwind(4)]
    fn empty_crypto_storage_does_not_allocate_or_charge() {
        let room = Arc::new(Room { used: AtomicUsize::new(0), limit: 0 });
        let handle = BudgetHandle::from_shared(room.clone());
        let ((), cost) = measure(|| {
            let mut operation = CryptoRoom::new(Some(handle.clone()));
            assert!(operation.reserve(0));
            let value = operation.boxed::<()>().unwrap().build(());
            let output = operation.bytes(0).unwrap().zeroed();
            drop((value, output, operation));
            assert_eq!(room.used.load(Ordering::Relaxed), 0);
        });
        assert_eq!(cost.peak, 0);
        assert_eq!(cost.requested, 0);
        core::mem::forget((handle, room));
    }
}

counted_proof! {
    #[kani::unwind(6)]
    fn shared_parsed_storage_keeps_one_payment_until_last_drop() {
        let reversed: bool = kani::any();
        let input: [u8; 3] = kani::any();
        let header = PaidShared::<Vec<u8>>::allocation_bytes().unwrap();
        let room = Arc::new(Room { used: AtomicUsize::new(0), limit: header + 3 });
        let handle = BudgetHandle::from_shared(room.clone());
        let ((), cost) = measure(|| {
            let mut operation = CryptoRoom::new(Some(handle.clone()));
            assert!(operation.reserve(header + 3));
            let backing = operation.bytes(3).unwrap();
            let value = backing.value(input.to_vec());
            let first = value.share(operation.bytes(header).unwrap()).unwrap();
            let second = first.clone();
            drop(operation);
            assert_eq!(so_far().live, header + 3);
            assert_eq!(room.used.load(Ordering::Relaxed), header + 3);
            let survivor = if reversed { drop(second); first } else { drop(first); second };
            assert_eq!(survivor.as_slice(), input);
            assert_eq!(room.used.load(Ordering::Relaxed), header + 3);
            drop(survivor);
            assert_eq!(room.used.load(Ordering::Relaxed), 0);
        });
        assert_eq!(cost.peak, header + 3);
        assert_eq!(cost.requested, header + 3);
        assert_eq!(cost.live, 0);
        core::mem::forget((handle, room));
    }
}

#[repr(align(64))]
struct Aligned(u8);

counted_proof! {
    #[kani::unwind(4)]
    fn shared_storage_pays_alignment_and_refuses_a_short_header() {
        let fits: bool = kani::any();
        let input: u8 = kani::any();
        let header = PaidShared::<Aligned>::allocation_bytes().unwrap();
        let room = Arc::new(Room { used: AtomicUsize::new(0), limit: header });
        let handle = BudgetHandle::from_shared(room.clone());
        let ((), cost) = measure(|| {
            let mut operation = CryptoRoom::new(Some(handle.clone()));
            assert!(operation.reserve(header));
            let value = operation.bytes(0).unwrap().value(Aligned(input));
            let shared = value.share(operation.bytes(header - usize::from(!fits)).unwrap());
            if fits {
                let shared = shared.unwrap();
                assert_eq!(shared.0, input);
                drop(operation);
                assert_eq!(so_far().live, header);
                assert_eq!(room.used.load(Ordering::Relaxed), header);
                drop(shared);
            } else {
                assert!(matches!(shared, Err(Error::InvalidCryptoBudget)));
                drop(operation);
            }
            assert_eq!(room.used.load(Ordering::Relaxed), 0);
        });
        assert_eq!(cost.peak, if fits { header } else { 0 });
        assert_eq!(cost.requested, if fits { header } else { 0 });
        assert_eq!(cost.live, 0);
        core::mem::forget((handle, room));
    }
}
