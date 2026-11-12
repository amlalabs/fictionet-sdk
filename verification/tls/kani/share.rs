//! Counts storage shared after it is paid for (`share_paid`): the heap a
//! value holds and the shared allocation charged before either is made,
//! a byte short refused with nothing made, and the payment returned only
//! after the last owner frees both. Refunds check live bytes at the
//! refund itself.

use core::sync::atomic::{AtomicUsize, Ordering};

use super::*;
use crate::budget::{BudgetHandle, BufferBudget};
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
        // Paid before allocating: what is live is already covered.
        assert!(so_far().live <= used);
        self.used.store(used + bytes, Ordering::Relaxed);
        true
    }

    fn give_back(&self, bytes: usize) {
        let after = self.used.fetch_sub(bytes, Ordering::Relaxed) - bytes;
        assert!(so_far().live <= after);
    }
}

counted_proof! {
    #[kani::unwind(6)]
    fn shared_storage_is_paid_before_it_is_made_and_until_the_last_owner_frees_it() {
        let nested = 3;
        let shared = PaidShared::<Vec<u8>>::allocation_bytes().unwrap();
        let limit = match kani::any::<bool>() {
            false => nested + shared - 1,
            true => nested + shared,
        };
        let room = Arc::new(Room {
            used: AtomicUsize::new(0),
            limit,
        });
        let account = Some(BudgetHandle::from_shared(room.clone()));
        let ((), cost) = measure(|| {
            let Some(value) = share_paid(&account, nested, || alloc::vec![1u8, 2, 3]) else {
                assert_eq!(limit, nested + shared - 1);
                assert_eq!(room.used.load(Ordering::Relaxed), 0);
                return;
            };
            assert_eq!(room.used.load(Ordering::Relaxed), nested + shared);
            let other = value.clone();
            drop(value);
            assert_eq!(room.used.load(Ordering::Relaxed), nested + shared);
            assert_eq!(other[..], [1, 2, 3]);
            drop(other);
            assert_eq!(room.used.load(Ordering::Relaxed), 0);
        });
        assert!(cost.peak <= nested + shared);
        core::mem::forget((account, room));
    }
}
