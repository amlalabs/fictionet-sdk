//! Counts the production descriptor reservation, including simultaneous
//! old and replacement allocations. Input is not decrypted until it fits.

use core::sync::atomic::{AtomicUsize, Ordering};

use super::*;
use crate::budget::BufferBudget;
use crate::counting::{counted_proof, measure};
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
        self.used.store(used + bytes, Ordering::Relaxed);
        self.most.fetch_max(used + bytes, Ordering::Relaxed);
        true
    }

    fn give_back(&self, bytes: usize) {
        self.used.fetch_sub(bytes, Ordering::Relaxed);
    }
}

counted_proof! {
    #[kani::unwind(8)]
    fn span_growth_is_paid_and_refusal_keeps_input() {
        let span = size_of::<FragmentSpan>();
        // Initial capacity, one short, and replacement overlap at 4 + 8
        // descriptors. The fourth input reaches the replacement allocation.
        let limit = match kani::any::<u8>() % 4 {
            0 => 0,
            1 => 4 * span - 1,
            2 => 12 * span - 1,
            _ => 12 * span,
        };
        let room = Arc::new(Room {
            used: AtomicUsize::new(0),
            most: AtomicUsize::new(0),
            limit,
        });
        let account = crate::budget::BudgetHandle::from_shared(room.clone());
        let input: [u8; 5] = kani::any();
        let ((), cost) = measure(|| {
            let mut deframer = HandshakeDeframer::paid_with(Paid::open(&Some(account)));
            for i in 0..5 {
                let before = deframer.spans.len();
                let paid = room.used.load(Ordering::Relaxed);
                if !deframer.reserve_input() {
                    assert_eq!(deframer.spans.len(), before);
                    assert_eq!(room.used.load(Ordering::Relaxed), paid);
                    break;
                }
                deframer.input_message(
                    InboundPlainMessage {
                        typ: ContentType::Handshake,
                        version: ProtocolVersion::TLSv1_3,
                        payload: &input[i..i+1],
                    },
                    &Locator::new(&input),
                    i + 1,
                );
                assert_eq!(deframer.spans.len(), before + 1);
                assert!(deframer.spans.capacity() * span <= room.used.load(Ordering::Relaxed));
            }
            core::mem::forget(deframer);
        });
        assert!(cost.peak <= room.most.load(Ordering::Relaxed));
        // Two geometric allocations: four descriptors then eight. No
        // payload is copied into descriptor storage.
        assert!(cost.requested <= 12 * span);
    }
}
