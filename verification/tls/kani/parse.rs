//! The real ECH list parser crosses a descriptor growth boundary.

use alloc::vec::Vec;

use crate::counting::{counted_proof, measure};
use crate::msgs::codec::{Codec, Reader};
use crate::msgs::handshake::EchConfigPayload;

counted_proof! {
    #[kani::unwind(36)]
    fn ech_config_descriptor_growth_fits_parse_room() {
        // Unknown versions with empty contents need only four wire bytes,
        // but retain the full enum layout of a recognized configuration.
        const WIRE: [u8; 2 + 33 * 4] = {
            let mut bytes = [0; 2 + 33 * 4];
            bytes[1] = 33 * 4;
            bytes
        };
        let wire = &WIRE;
        let ((), cost) = measure(|| {
            let mut reader = Reader::init(wire);
            let mut configs = Vec::<EchConfigPayload>::read(&mut reader).unwrap();
            assert_eq!(configs.len(), 33);
            assert!(!reader.any_left());
            // Check every decoded value while consuming it, so an unexpected
            // recognized configuration fails before its unrelated nested
            // destructor paths are explored by the solver.
            for _ in 0..33 {
                match configs.pop() {
                    Some(EchConfigPayload::Unknown { version, contents }) => {
                        assert!(matches!(version, crate::msgs::enums::EchVersion::Unknown(0)));
                        assert!(contents.0.is_empty());
                        drop(contents);
                    }
                    _ => panic!("expected an empty unknown ECH configuration"),
                }
            }
            assert!(configs.is_empty());
            drop(configs);
        });
        assert!(cost.peak <= super::parse_room(crate::common_state::Side::Client, wire.len()));
        // Geometric growth requests fewer than four slots per element;
        // parsing room already includes three, with the fourth here.
        assert!(cost.requested <= super::parse_room(crate::common_state::Side::Client, wire.len())
            + wire.len() * size_of::<EchConfigPayload>() / 4);
        assert_eq!(cost.live, 0);
    }
}

struct Room {
    used: core::sync::atomic::AtomicUsize,
    limit: usize,
}

impl super::BufferBudget for Room {
    fn take(&self, bytes: usize) -> bool {
        use core::sync::atomic::Ordering;
        let used = self.used.load(Ordering::Relaxed);
        if bytes > self.limit - used {
            return false;
        }
        self.used.store(used + bytes, Ordering::Relaxed);
        true
    }

    fn give_back(&self, bytes: usize) {
        let left = self
            .used
            .fetch_sub(bytes, core::sync::atomic::Ordering::Relaxed)
            - bytes;
        assert!(crate::counting::so_far().live <= left);
    }
}

counted_proof! {
    #[kani::unwind(6)]
    fn client_alpn_clone_is_admitted_and_freed_before_refund() {
        use core::sync::atomic::{AtomicUsize, Ordering};
        use crate::msgs::handshake::{ClientExtensionsInput, ProtocolName};
        use crate::sync::Arc;

        let input: [u8; 3] = kani::any();
        let protocols = [input.to_vec()];
        let fits: bool = kani::any();
        let bytes = size_of::<ProtocolName>() + 3;
        let room = Arc::new(Room { used: AtomicUsize::new(0), limit: bytes - usize::from(!fits) });
        let account = Some(super::BudgetHandle::from_shared(room.clone()));
        let ((), cost) = measure(|| {
            let payment = ClientExtensionsInput::reserve_alpn(&protocols, &account);
            if fits {
                let value = ClientExtensionsInput::clone_alpn(&protocols, payment.unwrap());
                assert_eq!(value.protocols_bytes().unwrap(), bytes);
                assert_eq!(value.protocols.as_ref().unwrap()[0].as_ref(), input);
                assert!(crate::counting::so_far().live <= room.used.load(Ordering::Relaxed));
                drop(value);
            } else {
                assert!(matches!(payment, Err(crate::Error::BudgetExhausted)));
            }
            assert_eq!(room.used.load(Ordering::Relaxed), 0);
        });
        assert_eq!(cost.peak, if fits { bytes } else { 0 });
        assert_eq!(cost.requested, if fits { bytes } else { 0 });
        assert_eq!(cost.live, 0);
        core::mem::forget((protocols, account, room));
    }
}

counted_proof! {
    #[kani::unwind(6)]
    fn retained_ech_copy_is_admitted_before_cloning() {
        use core::sync::atomic::{AtomicUsize, Ordering};
        use crate::budget::crypto::CryptoRoom;
        use crate::msgs::base::PayloadU16;
        use crate::msgs::enums::{HpkeAead, HpkeKdf};
        use crate::msgs::handshake::{EncryptedClientHello, EncryptedClientHelloOuter, HpkeSymmetricCipherSuite};
        use crate::sync::Arc;

        let input: [u8; 3] = kani::any();
        let original = EncryptedClientHello::Outer(EncryptedClientHelloOuter {
            cipher_suite: HpkeSymmetricCipherSuite { kdf_id: HpkeKdf::Unknown(7), aead_id: HpkeAead::Unknown(7) },
            config_id: 1,
            enc: PayloadU16::new(input[..2].to_vec()),
            payload: PayloadU16::new(input.to_vec()),
        });
        let fits: bool = kani::any();
        let room = Arc::new(Room { used: AtomicUsize::new(0), limit: 5 });
        let handle = super::BudgetHandle::from_shared(room.clone());
        let ((), cost) = measure(|| {
            let mut operation = CryptoRoom::new(Some(handle.clone()));
            assert!(operation.reserve(5 - usize::from(!fits)));
            let copied = original.clone_paid(&mut operation);
            if fits {
                let copied = copied.unwrap();
                operation.release();
                assert_eq!(crate::counting::so_far().live, 5);
                assert_eq!(room.used.load(Ordering::Relaxed), 5);
                let EncryptedClientHello::Outer(outer) = &*copied else { unreachable!() };
                assert_eq!(outer.enc.0.as_slice(), &input[..2]);
                assert_eq!(outer.payload.0.as_slice(), input);
                drop(copied);
            } else {
                assert!(matches!(copied, Err(crate::Error::InvalidCryptoBudget)));
                operation.release();
            }
            assert_eq!(room.used.load(Ordering::Relaxed), 0);
        });
        assert_eq!(cost.peak, if fits { 5 } else { 0 });
        assert_eq!(cost.requested, if fits { 5 } else { 0 });
        assert_eq!(cost.live, 0);
        core::mem::forget((original, handle, room));
    }
}
