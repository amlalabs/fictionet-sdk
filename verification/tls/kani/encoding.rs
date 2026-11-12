//! Counts a flight's encoding grown for messages admitted to it
//! (`Encoding::grow_to`, behind `HandshakeFlight::admit`): the replacement
//! paid together with the old allocation while both live, at least twice
//! the old capacity, the old payment returned only after it is freed, and
//! refusal changing nothing. Refunds check live bytes at the refund itself.

use core::sync::atomic::{AtomicUsize, Ordering};

use super::*;
use crate::budget::{BudgetHandle, BufferBudget};
use crate::counting::{counted_proof, measure, so_far};
use crate::sync::Arc;

struct Room {
    used: AtomicUsize,
    most: AtomicUsize,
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
        self.most.fetch_max(used + bytes, Ordering::Relaxed);
        true
    }

    fn give_back(&self, bytes: usize) {
        let after = self.used.fetch_sub(bytes, Ordering::Relaxed) - bytes;
        assert!(so_far().live <= after);
    }
}

counted_proof! {
    #[kani::unwind(10)]
    fn admitted_encoding_growth_is_paid_with_the_old_and_refunded_after_free() {
        // Three bytes encoded, then five more admitted: the replacement
        // holds twice the old capacity, and both are live while copying.
        let first = 3;
        let grown = 2 * first;
        let limit = match kani::any::<bool>() {
            false => first + grown - 1,
            true => first + grown,
        };
        let room = Arc::new(Room {
            used: AtomicUsize::new(0),
            most: AtomicUsize::new(0),
            limit,
        });
        let account = Some(BudgetHandle::from_shared(room.clone()));
        let ((), cost) = measure(|| {
            let mut paid = Paid::open(&account);
            assert!(paid.grow_by(first));
            let mut encoding = Encoding {
                body: Vec::with_capacity(first),
                paid,
            };
            encoding.body.extend_from_slice(&[1, 2, 3]);
            if !encoding.grow_to(first + 2) {
                // Refused: the bytes and their payment are unchanged.
                assert_eq!(limit, first + grown - 1);
                assert!(encoding.body[..] == [1, 2, 3] && encoding.body.capacity() == first);
                assert_eq!(room.used.load(Ordering::Relaxed), first);
            } else {
                assert!(encoding.body[..] == [1, 2, 3] && encoding.body.capacity() == grown);
                assert_eq!(room.used.load(Ordering::Relaxed), grown);
            }
            drop(encoding);
            assert_eq!(room.used.load(Ordering::Relaxed), 0);
        });
        assert!(cost.peak <= room.most.load(Ordering::Relaxed));
        core::mem::forget((account, room));
    }
}
