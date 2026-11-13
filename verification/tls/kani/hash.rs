//! Concrete ring context creation, forking and replacement under counting.
//! Digest compression is exercised by runtime replays, not substituted here.

use super::*;
use crate::budget::{BudgetHandle, BufferBudget};
use crate::counting::{counted_proof, measure, so_far};
use crate::crypto::hash::Context as _;
use crate::crypto::hash::Hash as _;
use crate::sync::Arc;
use core::sync::atomic::{AtomicUsize, Ordering};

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
        let left = self.used.fetch_sub(bytes, Ordering::Relaxed) - bytes;
        assert!(so_far().live <= left);
    }
}

counted_proof! {
    #[kani::unwind(10)]
    fn hash_construction_refuses_before_allocating() {
        let algorithm = if kani::any() { &SHA256 } else { &SHA384 };
        let bytes = algorithm.start_size();
        let fits: bool = kani::any();
        let budget = Arc::new(Room { used: AtomicUsize::new(0), limit: if fits { bytes } else { bytes - 1 } });
        let mut room = CryptoRoom::new(Some(BudgetHandle::from_shared(budget.clone())));
        let ((), cost) = measure(|| {
            assert_eq!(room.reserve(bytes), fits);
            let context = algorithm.start(&mut room);
            assert_eq!(context.is_ok(), fits);
            assert!(so_far().live <= budget.used.load(Ordering::Relaxed));
            drop(context);
            assert_eq!(budget.used.load(Ordering::Relaxed), 0);
        });
        assert!(cost.peak <= if fits { bytes } else { 0 });
        assert!(cost.requested <= if fits { bytes } else { 0 });
        core::mem::forget((room, budget));
    }
}

counted_proof! {
    #[kani::unwind(10)]
    fn hash_fork_pays_overlap_and_recycles_after_freeing() {
        let bytes = SHA256.start_size();
        let fits: bool = kani::any();
        let budget = Arc::new(Room { used: AtomicUsize::new(0), limit: if fits { 2 * bytes } else { 2 * bytes - 1 } });
        let mut room = CryptoRoom::new(Some(BudgetHandle::from_shared(budget.clone())));
        let ((), cost) = measure(|| {
            assert!(room.reserve(bytes));
            let context = SHA256.start(&mut room).unwrap();
            assert_eq!(room.reserve(bytes), fits);
            let fork = context.fork(&mut room);
            assert_eq!(fork.is_ok(), fits);
            assert!(so_far().live <= budget.used.load(Ordering::Relaxed));
            drop(fork);
            context.recycle(&mut room);
            assert_eq!(so_far().live, 0);
            assert_eq!(budget.used.load(Ordering::Relaxed), bytes);
            let context = SHA256.start(&mut room).unwrap();
            drop(context);
            assert_eq!(budget.used.load(Ordering::Relaxed), 0);
        });
        assert!(cost.peak <= if fits { 2 * bytes } else { bytes });
        assert!(cost.requested <= if fits { 3 * bytes } else { 2 * bytes });
        core::mem::forget((room, budget));
    }
}
