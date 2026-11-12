//! Protocol copies and signing-input storage, independent of key arithmetic.

use super::*;
use crate::budget::{BudgetHandle, BufferBudget};
use crate::counting::{counted_proof, measure, so_far};
use crate::crypto::{ActiveKeyExchange, SharedSecret};
use crate::msgs::handshake::Random;
use crate::sync::Arc;
use alloc::boxed::Box;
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

struct Public([u8; 8]);
impl ActiveKeyExchange for Public {
    fn pub_key(&self) -> &[u8] {
        &self.0
    }
    fn group(&self) -> crate::NamedGroup {
        crate::NamedGroup::X25519
    }
    fn ffdhe_group(&self) -> Option<crate::ffdhe_groups::FfdheGroup<'static>> {
        None
    }
    fn complete(self: Box<Self>, _: &[u8], _: BytePayment) -> Result<SharedSecret, Error> {
        Err(Error::InvalidCryptoBudget)
    }
}

counted_proof! {
    #[kani::unwind(80)]
    fn server_key_exchange_copies_are_admitted_before_allocation() {
        let public = Public(kani::any());
        // The randoms' bytes do not change what is allocated.
        let randoms = ConnectionRandoms::new(Random([1; 32]), Random([2; 32]));
        let fits: bool = kani::any();
        let expected = server_kx_sizes(public.group(), public.pub_key().len(), None).unwrap();
        let bytes = expected.0 + 64 + expected.1;
        let checked = Arc::new(Checked { used: AtomicUsize::new(0) });
        let handle = BudgetHandle::from_shared(checked.clone());
        let ((), cost) = measure(|| {
            let mut room = CryptoRoom::new(Some(handle.clone()));
            assert!(room.reserve(bytes - usize::from(!fits)));
            let input = match ServerKxInput::new(&public, expected, &randoms, &mut room) {
                Ok(input) => Some(input),
                Err(error) => {
                    assert!(matches!(error, Error::InvalidCryptoBudget));
                    // This variant owns no heap; skipping its drop glue
                    // keeps CBMC from unwinding the error's ECH vectors.
                    core::mem::forget(error);
                    None
                }
            };
            assert_eq!(input.is_some(), fits);
            drop(room);
            if let Some(input) = input {
                assert_eq!(&input.message()[..32], &randoms.client);
                assert_eq!(&input.message()[32..64], &randoms.server);
                assert_eq!(&input.message()[68..], public.pub_key());
                assert_eq!(checked.used.load(Ordering::Relaxed), bytes);
                assert_eq!(so_far().live, bytes);
                drop(input);
            }
            assert_eq!(checked.used.load(Ordering::Relaxed), 0);
        });
        assert_eq!(cost.requested, if fits { bytes } else { 0 });
        assert_eq!(cost.peak, if fits { bytes } else { 0 });
        assert_eq!(cost.live, 0);
        core::mem::forget((handle, checked));
    }
}

counted_proof! {
    #[kani::unwind(12)]
    fn client_key_exchange_payload_keeps_its_exact_payment() {
        let public: [u8; 8] = kani::any();
        let fits: bool = kani::any();
        let bytes = 1 + public.len();
        let checked = Arc::new(Checked { used: AtomicUsize::new(0) });
        let handle = BudgetHandle::from_shared(checked.clone());
        let ((), cost) = measure(|| {
            let mut room = CryptoRoom::new(Some(handle.clone()));
            assert!(room.reserve(bytes - usize::from(!fits)));
            let payload = client_kx_payload(crate::NamedGroup::X25519, &public, &mut room);
            assert_eq!(payload.is_ok(), fits);
            drop(room);
            if let Ok(payload) = payload {
                assert_eq!(payload[0], public.len() as u8);
                assert_eq!(&payload[1..], &public);
                assert_eq!(checked.used.load(Ordering::Relaxed), bytes);
                drop(payload);
            }
            assert_eq!(checked.used.load(Ordering::Relaxed), 0);
        });
        assert_eq!(cost.requested, if fits { bytes } else { 0 });
        assert_eq!(cost.peak, if fits { bytes } else { 0 });
        assert_eq!(cost.live, 0);
        core::mem::forget((handle, checked));
    }
}
