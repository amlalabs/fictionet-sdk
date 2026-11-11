//! Admission arithmetic before session storage is allocated. This proves
//! the actual Paid::grow_by operation, including overflow and refusal;
//! it is not a proof of the allocations made by a whole TLS session.

use core::sync::atomic::{AtomicUsize, Ordering};

use super::{BufferBudget, Paid};
use crate::counting::{counted_proof, measure};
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
        self.used.fetch_sub(bytes, Ordering::Relaxed);
    }
}

counted_proof! {
    #[kani::unwind(4)]
    fn growth_refuses_overflow_and_preserves_the_charge() {
        let first: usize = kani::any();
        let more: usize = kani::any();
        let limit: usize = kani::any();
        kani::assume(first <= limit);
        let room = Arc::new(Room {
            used: AtomicUsize::new(0),
            limit,
        });
        let account = crate::budget::BudgetHandle::from_shared(room.clone());
        let ((), cost) = measure(|| {
            let mut paid = Paid::open(&Some(account));
            assert!(paid.grow_by(first));
            let admitted = paid.grow_by(more);
            // Subtraction is defined by first <= limit. The assertion
            // does not duplicate the implementation's checked addition.
            assert_eq!(admitted, more <= limit - first);
            let expected = if admitted { first + more } else { first };
            assert_eq!(paid.bytes(), expected);
            assert_eq!(room.used.load(Ordering::Relaxed), expected);
            drop(paid);
            assert_eq!(room.used.load(Ordering::Relaxed), 0);
        });
        // The caller's budget was allocated before measure reset the
        // counter. Do not free that fixture through the measured allocator.
        core::mem::forget(room);
        assert!(cost.peak <= 0);
        assert!(cost.requested <= 0);
    }
}
