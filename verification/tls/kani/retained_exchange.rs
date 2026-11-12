//! The nested TLS12 exchange parser transfers payment for retained vectors.

use super::*;
use crate::budget::{BudgetHandle, BufferBudget};
use crate::counting::{counted_proof, measure, so_far};
use crate::msgs::handshake::ServerKeyExchangePayload;
use core::sync::atomic::{AtomicUsize, Ordering};

struct Checked {
    used: AtomicUsize,
}
impl BufferBudget for Checked {
    fn take(&self, bytes: usize) -> bool {
        self.used.fetch_add(bytes, Ordering::Relaxed);
        true
    }
    fn give_back(&self, bytes: usize) {
        let after = self.used.fetch_sub(bytes, Ordering::Relaxed) - bytes;
        assert!(so_far().live <= after);
    }
}

counted_proof! {
    #[kani::unwind(32)]
    fn retained_exchange_vectors_outlive_the_parsing_reservation() {
        let public: [u8; 8] = kani::any();
        let signature: [u8; 4] = kani::any();
        let mut wire = [0; 20];
        wire[..4].copy_from_slice(&[3, 0, 29, 8]);
        wire[4..12].copy_from_slice(&public);
        wire[12..16].copy_from_slice(&[4, 1, 0, 4]);
        wire[16..].copy_from_slice(&signature);
        let params_len = 4 + public.len();
        let retained = params_len + signature.len();
        let payload = ServerKeyExchangePayload::Unknown(Payload::new(wire));
        let checked = Arc::new(Checked { used: AtomicUsize::new(0) });
        let handle = BudgetHandle::from_shared(checked.clone());
        let ((), cost) = measure(|| {
            let mut common = CommonState::new(Side::Client);
            common.pay_from(Some(handle.clone()));
            assert!(common.reserve_parse(wire.len()));
            let details = ServerKxDetails::decode(&payload, KeyExchangeAlgorithm::ECDHE, &mut common).unwrap();
            drop(common);
            assert_eq!(checked.used.load(Ordering::Relaxed), retained);
            assert_eq!(so_far().live, retained);
            assert_eq!(&details.kx_params[4..], &public);
            assert_eq!(details.kx_sig.signature(), &signature);
            drop(details);
            assert_eq!(checked.used.load(Ordering::Relaxed), 0);
        });
        assert_eq!(cost.requested, public.len() + retained);
        assert_eq!(cost.peak, public.len() + retained);
        assert_eq!(cost.live, 0);
        core::mem::forget((payload, handle, checked));
    }
}
