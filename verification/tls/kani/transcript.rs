//! Counts the production transcript storage: growth admitted before the
//! message that needs it, old and replacement allocations paid together,
//! the old payment refunded only after its allocation is freed, refusal
//! changing nothing, and bytes past admission never allocated. Refunds
//! check live bytes at the refund itself.

use core::sync::atomic::{AtomicUsize, Ordering};

use super::*;
use crate::budget::BufferBudget;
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
    fn transcript_growth_is_admitted_paid_and_refunded_after_free() {
        // Three bytes kept, then five admitted: the replacement holds at
        // least twice the old capacity and both are live while copying.
        let first = 3;
        let grown = 8;
        let limit = match kani::any::<u8>() % 3 {
            0 => first - 1,
            1 => first + grown - 1,
            _ => first + grown,
        };
        let room = Arc::new(Room {
            used: AtomicUsize::new(0),
            most: AtomicUsize::new(0),
            limit,
        });
        let account = Some(crate::budget::BudgetHandle::from_shared(room.clone()));
        let input: [u8; 8] = [1, 2, 3, 4, 5, 6, 7, 8];
        let ((), cost) = measure(|| {
            let mut transcript = TranscriptBytes::new(&account);
            if !transcript.admit(first) {
                assert_eq!(room.used.load(Ordering::Relaxed), 0);
                assert_eq!(transcript.bytes.capacity(), 0);
                core::mem::forget(transcript);
                return;
            }
            transcript.extend(&input[..first]);
            let paid = room.used.load(Ordering::Relaxed);
            assert_eq!(paid, transcript.bytes.capacity());
            if !transcript.admit(5) {
                // Refused: the bytes and their payment are unchanged.
                assert!(!transcript.lost && transcript.bytes[..] == input[..first]);
                assert_eq!(room.used.load(Ordering::Relaxed), paid);
            } else {
                transcript.extend(&input[first..]);
                assert!(!transcript.lost && transcript.bytes[..] == input[..]);
                assert_eq!(room.used.load(Ordering::Relaxed), transcript.bytes.capacity());
            }
            // One byte past what was admitted is not allocated: the
            // transcript is freed and lost.
            let held = transcript.bytes.capacity();
            let past = [0u8; 9];
            transcript.extend(&past[..held - transcript.bytes.len() + 1]);
            assert!(transcript.lost && transcript.bytes.capacity() == 0);
            assert_eq!(room.used.load(Ordering::Relaxed), 0);
            core::mem::forget(transcript);
        });
        assert!(cost.peak <= room.most.load(Ordering::Relaxed));
        assert!(cost.requested <= first + grown);
        core::mem::forget((account, room));
    }
}
