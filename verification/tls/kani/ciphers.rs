//! Refusal reaches each concrete provider before native key construction.
//! Runtime replays cover successful construction and overlapping keys. The
//! TLS 1.2 proofs exist where rustls is built with TLS 1.2.

use super::*;
use crate::budget::{BudgetHandle, BufferBudget};
use crate::counting::{counted_proof, measure};
use crate::sync::Arc;
use core::sync::atomic::{AtomicUsize, Ordering};

struct Room(AtomicUsize);
impl BufferBudget for Room {
    fn take(&self, bytes: usize) -> bool {
        self.0.fetch_add(bytes, Ordering::Relaxed);
        true
    }
    fn give_back(&self, bytes: usize) {
        self.0.fetch_sub(bytes, Ordering::Relaxed);
    }
}

fn expect_refusal<T>(result: Result<T, InvalidCryptoBudget>) {
    assert!(matches!(result, Err(InvalidCryptoBudget)));
}

fn refuse_tls13<T: Tls13AeadAlgorithm>(algorithm: &T, key: [u8; 32], room: &mut CryptoRoom) {
    assert!(room.reserve(algorithm.encrypter_size() - 1));
    expect_refusal(algorithm.encrypter(
        AeadKey::from(key).with_length(algorithm.key_len()),
        Iv::default(),
        room,
    ));
    room.release();
    assert!(room.reserve(algorithm.decrypter_size() - 1));
    expect_refusal(algorithm.decrypter(
        AeadKey::from(key).with_length(algorithm.key_len()),
        Iv::default(),
        room,
    ));
    room.release();
}

#[cfg(feature = "tls12")]
fn refuse_tls12<T: crate::crypto::cipher::Tls12AeadAlgorithm>(
    algorithm: &T,
    key: [u8; 32],
    room: &mut CryptoRoom,
) {
    let shape = algorithm.key_block_shape();
    let iv = [0; 12];
    let extra = [0; 8];
    assert!(room.reserve(algorithm.encrypter_size() - 1));
    expect_refusal(algorithm.encrypter(
        AeadKey::from(key).with_length(shape.enc_key_len),
        &iv[..shape.fixed_iv_len],
        &extra[..shape.explicit_nonce_len],
        room,
    ));
    room.release();
    assert!(room.reserve(algorithm.decrypter_size() - 1));
    expect_refusal(algorithm.decrypter(
        AeadKey::from(key).with_length(shape.enc_key_len),
        &iv[..shape.fixed_iv_len],
        room,
    ));
    room.release();
}

counted_proof! {
    // Refusal still zeroizes the supplied 32 byte key on the stack.
    #[kani::unwind(33)]
    fn tls13_aes128_refusal_precedes_native_key_construction() {
        let budget = Arc::new(Room(AtomicUsize::new(0)));
        let mut room = CryptoRoom::new(Some(BudgetHandle::from_shared(budget.clone())));
        let key: [u8; 32] = kani::any();
        let ((), cost) = measure(|| {
            refuse_tls13(&Aes128GcmAead(AeadAlgorithm(&aead::AES_128_GCM)), key, &mut room);
            assert_eq!(budget.0.load(Ordering::Relaxed), 0);
        });
        assert_eq!(cost.peak, 0);
        assert_eq!(cost.requested, 0);
        assert_eq!(cost.live, 0);
        core::mem::forget((room, budget));
    }
}

counted_proof! {
    // Refusal still zeroizes the supplied 32 byte key on the stack.
    #[kani::unwind(33)]
    fn tls13_aes256_refusal_precedes_native_key_construction() {
        let budget = Arc::new(Room(AtomicUsize::new(0)));
        let mut room = CryptoRoom::new(Some(BudgetHandle::from_shared(budget.clone())));
        let key: [u8; 32] = kani::any();
        let ((), cost) = measure(|| {
            refuse_tls13(&Aes256GcmAead(AeadAlgorithm(&aead::AES_256_GCM)), key, &mut room);
            assert_eq!(budget.0.load(Ordering::Relaxed), 0);
        });
        assert_eq!(cost.peak, 0);
        assert_eq!(cost.requested, 0);
        assert_eq!(cost.live, 0);
        core::mem::forget((room, budget));
    }
}

counted_proof! {
    // Refusal still zeroizes the supplied 32 byte key on the stack.
    #[kani::unwind(33)]
    fn tls13_chacha_refusal_precedes_native_key_construction() {
        let budget = Arc::new(Room(AtomicUsize::new(0)));
        let mut room = CryptoRoom::new(Some(BudgetHandle::from_shared(budget.clone())));
        let key: [u8; 32] = kani::any();
        let ((), cost) = measure(|| {
            refuse_tls13(&Chacha20Poly1305Aead(AeadAlgorithm(&aead::CHACHA20_POLY1305)), key, &mut room);
            assert_eq!(budget.0.load(Ordering::Relaxed), 0);
        });
        assert_eq!(cost.peak, 0);
        assert_eq!(cost.requested, 0);
        assert_eq!(cost.live, 0);
        core::mem::forget((room, budget));
    }
}

#[cfg(feature = "tls12")]
counted_proof! {
    // Refusal still zeroizes the supplied 32 byte key on the stack.
    #[kani::unwind(33)]
    fn tls12_aes128_refusal_precedes_native_key_construction() {
        let budget = Arc::new(Room(AtomicUsize::new(0)));
        let mut room = CryptoRoom::new(Some(BudgetHandle::from_shared(budget.clone())));
        let key: [u8; 32] = kani::any();
        let ((), cost) = measure(|| {
            refuse_tls12(&super::super::tls12::AES128_GCM, key, &mut room);
            assert_eq!(budget.0.load(Ordering::Relaxed), 0);
        });
        assert_eq!(cost.peak, 0);
        assert_eq!(cost.requested, 0);
        assert_eq!(cost.live, 0);
        core::mem::forget((room, budget));
    }
}

#[cfg(feature = "tls12")]
counted_proof! {
    // Refusal still zeroizes the supplied 32 byte key on the stack.
    #[kani::unwind(33)]
    fn tls12_aes256_refusal_precedes_native_key_construction() {
        let budget = Arc::new(Room(AtomicUsize::new(0)));
        let mut room = CryptoRoom::new(Some(BudgetHandle::from_shared(budget.clone())));
        let key: [u8; 32] = kani::any();
        let ((), cost) = measure(|| {
            refuse_tls12(&super::super::tls12::AES256_GCM, key, &mut room);
            assert_eq!(budget.0.load(Ordering::Relaxed), 0);
        });
        assert_eq!(cost.peak, 0);
        assert_eq!(cost.requested, 0);
        assert_eq!(cost.live, 0);
        core::mem::forget((room, budget));
    }
}

#[cfg(feature = "tls12")]
counted_proof! {
    // Refusal still zeroizes the supplied 32 byte key on the stack.
    #[kani::unwind(33)]
    fn tls12_chacha_refusal_precedes_native_key_construction() {
        let budget = Arc::new(Room(AtomicUsize::new(0)));
        let mut room = CryptoRoom::new(Some(BudgetHandle::from_shared(budget.clone())));
        let key: [u8; 32] = kani::any();
        let ((), cost) = measure(|| {
            refuse_tls12(&super::super::tls12::ChaCha20Poly1305, key, &mut room);
            assert_eq!(budget.0.load(Ordering::Relaxed), 0);
        });
        assert_eq!(cost.peak, 0);
        assert_eq!(cost.requested, 0);
        assert_eq!(cost.live, 0);
        core::mem::forget((room, budget));
    }
}
