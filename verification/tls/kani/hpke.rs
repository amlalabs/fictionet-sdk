//! The default HPKE operation and concrete provider ownership boundary.
//! The tiny provider is a storage fixture, not cryptographic arithmetic.

use super::admission_fixture::*;
use super::*;
use crate::budget::{BudgetHandle, BufferBudget};
use crate::counting::{counted_proof, measure, so_far};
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
        let after = self.used.fetch_sub(bytes, Ordering::Relaxed) - bytes;
        assert!(so_far().live <= after);
    }
}

counted_proof! {
    #[kani::unwind(24)]
    fn hpke_operation_refuses_before_callbacks_and_keeps_its_outputs_paid() {
        // The plaintext's bytes do not change what is allocated.
        let plaintext = [5u8; 4];
        let fail: bool = kani::any();
        let aad = [if fail { 255 } else { 0 }];
        let required = Provider.setup_size(0, 0).unwrap() + Provider.seal_size(aad.len(), plaintext.len()).unwrap();
        let account = Arc::new(Room { used: AtomicUsize::new(0), limit: required });
        let handle = BudgetHandle::from_shared(account.clone());
        STARTS.store(0, Ordering::Relaxed);
        SEALS.store(0, Ordering::Relaxed);
        let ((), refused) = measure(|| {
            let mut operation = CryptoRoom::new(Some(handle.clone()));
            assert!(operation.reserve(required - 1));
            let Err(error) = Provider.seal(&[], &aad, &plaintext, &[], &mut operation, &mut UnusedRandom) else {
                panic!("sealed without room");
            };
            assert!(matches!(error, Error::InvalidCryptoBudget));
            // This variant owns no heap; skipping its drop glue keeps
            // CBMC from unwinding the error's other variants.
            core::mem::forget(error);
            assert_eq!(STARTS.load(Ordering::Relaxed), 0);
            assert_eq!(SEALS.load(Ordering::Relaxed), 0);
        });
        assert_eq!(refused.requested, 0);
        assert_eq!(refused.peak, 0);
        assert_eq!(account.used.load(Ordering::Relaxed), 0);
        let ((), cost) = measure(|| {
            let mut operation = CryptoRoom::new(Some(handle.clone()));
            assert!(operation.reserve(required));
            let result = Provider.seal(&[], &aad, &plaintext, &[], &mut operation, &mut UnusedRandom);
            assert_eq!(STARTS.load(Ordering::Relaxed), 1);
            assert_eq!(SEALS.load(Ordering::Relaxed), 1);
            drop(operation);
            match result {
                Err(error) => {
                assert!(fail);
                assert!(matches!(error, Error::InvalidCryptoBudget));
                core::mem::forget(error);
                assert_eq!(account.used.load(Ordering::Relaxed), 0);
            }
                Ok(outputs) => {
                assert!(!fail);
                assert_eq!(outputs.0.0.len(), ENCAPSULATED);
                assert_eq!(outputs.1.len(), plaintext.len() + TAG);
                assert_eq!(account.used.load(Ordering::Relaxed), ENCAPSULATED + plaintext.len() + TAG);
                assert_eq!(so_far().live, ENCAPSULATED + plaintext.len() + TAG);
                drop(outputs);
            }
            }
            assert_eq!(account.used.load(Ordering::Relaxed), 0);
        });
        assert_eq!(cost.live, 0);
        assert!(cost.peak <= required);
        core::mem::forget((handle, account));
    }
}
