//! Retry cookies are copied only after their concrete backing is admitted.

use super::*;
use crate::budget::crypto::CryptoRoom;
use crate::budget::{BudgetHandle, BufferBudget};
use crate::counting::{counted_proof, measure, so_far};
use core::sync::atomic::{AtomicUsize, Ordering};

struct Room {
    used: AtomicUsize,
}

impl BufferBudget for Room {
    fn take(&self, bytes: usize) -> bool {
        let used = self.used.load(Ordering::Relaxed);
        if bytes > 4 - used {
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
    #[kani::unwind(6)]
    fn retry_cookie_copy_keeps_its_payment_after_operation_release() {
        let input: [u8; 4] = kani::any();
        let cookie = PayloadU16::new(input.to_vec());
        let account = Arc::new(Room { used: AtomicUsize::new(0) });
        let handle = BudgetHandle::from_shared(account.clone());
        let ((), refused) = measure(|| {
            let mut room = CryptoRoom::new(Some(handle.clone()));
            assert!(room.reserve(input.len() - 1));
            assert!(matches!(copy_retry_cookie(&cookie, &mut room), Err(Error::InvalidCryptoBudget)));
        });
        assert_eq!(refused.requested, 0);
        assert_eq!(account.used.load(Ordering::Relaxed), 0);
        let ((), cost) = measure(|| {
            let mut room = CryptoRoom::new(Some(handle));
            assert!(room.reserve(input.len()));
            let copied = copy_retry_cookie(&cookie, &mut room).unwrap();
            drop(room);
            assert_eq!(copied.0, input);
            assert_eq!(account.used.load(Ordering::Relaxed), input.len());
            assert_eq!(so_far().live, input.len());
            drop(copied);
            assert_eq!(account.used.load(Ordering::Relaxed), 0);
        });
        assert_eq!(cost.requested, input.len());
        assert_eq!(cost.peak, input.len());
        assert_eq!(cost.live, 0);
    }
}

counted_proof! {
    #[kani::unwind(80)]
    fn retry_confirmation_borrows_its_cookie_and_extension_order() {
        use crate::msgs::codec::Codec;
        use crate::msgs::handshake::HelloRetryRequestExtensions;
        let cookie: [u8; 4] = kani::any();
        let confirmation: [u8; 8] = kani::any();
        let retry = HelloRetryRequest {
            legacy_version: ProtocolVersion::TLSv1_2,
            session_id: SessionId::empty(),
            cipher_suite: CipherSuite::TLS13_AES_128_GCM_SHA256,
            extensions: HelloRetryRequestExtensions {
                cookie: Some(PayloadU16::new(cookie.to_vec())),
                supported_versions: Some(ProtocolVersion::TLSv1_3),
                encrypted_client_hello: Some(Payload::new(confirmation.to_vec())),
                order: Some(vec![ExtensionType::Cookie, ExtensionType::SupportedVersions, ExtensionType::EncryptedClientHello]),
                ..Default::default()
            },
        };
        let original = HandshakeMessagePayload(HandshakePayload::HelloRetryRequest(retry.clone())).get_encoding();
        let mut encoded = Vec::with_capacity(original.len());
        let ((), cost) = measure(|| retry.encode_confirmation(&mut encoded));
        assert_eq!(encoded.len(), original.len());
        assert_eq!(cost.requested, 0);
        assert_eq!(cost.peak, 0);
        assert_eq!(cost.live, 0);
        assert_eq!(retry.cookie.as_ref().unwrap().0, cookie);
        assert_eq!(retry.encrypted_client_hello.as_ref().unwrap().bytes(), confirmation);
    }
}
