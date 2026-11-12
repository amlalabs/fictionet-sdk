//! Counts the shared adapter allocation and checks payment at the exact
//! refund point, including when a cloned handle is the last owner.
//! These are the typed production helpers used by BudgetHandle. Kani
//! cannot link Any downcasts; runtime replays cover the erased dispatch.

use super::{Adapter, BudgetHandle, BufferBudget};
use crate::counting::{counted_proof, measure, so_far};
use crate::sync::Arc;
use core::sync::atomic::{AtomicUsize, Ordering};

struct Room {
    used: AtomicUsize,
    limit: usize,
}
struct Relay(Arc<Room>);
struct Refund {
    room: Arc<Room>,
    bytes: usize,
}

impl BufferBudget for Relay {
    fn take(&self, bytes: usize) -> bool {
        let used = self.0.used.load(Ordering::Relaxed);
        if bytes > self.0.limit - used {
            return false;
        }
        self.0.used.store(used + bytes, Ordering::Relaxed);
        true
    }
    fn give_back(&self, bytes: usize) {
        let left = self.0.used.fetch_sub(bytes, Ordering::Relaxed) - bytes;
        assert!(so_far().live <= left);
    }
}
impl Drop for Refund {
    fn drop(&mut self) {
        Relay(self.room.clone()).give_back(self.bytes);
    }
}

counted_proof! {
    #[kani::unwind(4)]
    fn adapter_admission_and_final_owner_keep_the_header_paid() {
        let bytes = BudgetHandle::allocation_bytes::<Relay, Refund>().unwrap();
        let fits: bool = kani::any();
        let room = Arc::new(Room { used: AtomicUsize::new(0), limit: if fits { bytes } else { bytes - 1 } });
        let ((), cost) = measure(|| {
            let handle = Adapter::<Relay, Refund>::new(|bytes| {
                let budget = Relay(room.clone());
                if !budget.take(bytes) { return Err(crate::Error::BudgetExhausted); }
                Ok((budget, Refund { room: room.clone(), bytes }))
            });
            assert_eq!(handle.is_ok(), fits);
            if let Ok(handle) = handle {
                let last = handle.clone();
                Adapter::release(handle);
                assert_eq!(room.used.load(Ordering::Relaxed), bytes);
                assert!(so_far().live <= bytes);
                Adapter::release(last);
            }
            assert_eq!(room.used.load(Ordering::Relaxed), 0);
        });
        assert!(cost.peak <= if fits { bytes } else { 0 });
        assert!(cost.requested <= if fits { bytes } else { 0 });
        core::mem::forget(room);
    }
}
