//! Concrete storage ownership, independent of cryptographic arithmetic.
//! These proofs cover allocation admission, ownership, and destruction.

use alloc::boxed::Box;
use core::sync::atomic::{AtomicUsize, Ordering};

use super::*;
use crate::budget::BufferBudget;
use crate::counting::{counted_proof, measure, so_far};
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

struct Concrete([u8; 8]);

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
                let value = operation.boxed::<Concrete>().unwrap().build(Concrete(input))
                    .erase(|value| -> Box<dyn Value> { value });
                assert_eq!(value.bytes(), input);
                assert_eq!(so_far().live, size);
                value.recycle(&mut operation);
                assert_eq!(so_far().live, 0);
                assert_eq!(room.used.load(Ordering::Relaxed), size);
                let value = operation.boxed::<Concrete>().unwrap().build(Concrete(input));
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
