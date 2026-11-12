//! Client extension ordering uses the existing fixed protocol table.

use super::*;
use crate::counting::{counted_proof, measure};

counted_proof! {
    #[kani::unwind(32)]
    fn extension_ordering_is_inline_and_preserves_required_positions() {
        let seed: u16 = kani::any();
        let mut contiguous = ExtensionOrder::default();
        contiguous.push(ExtensionType::ExtendedMasterSecret);
        let extensions = ClientExtensions {
            order_seed: seed,
            early_data_request: Some(()),
            extended_master_secret_request: Some(()),
            session_ticket: Some(ClientSessionTicket::Request),
            encrypted_client_hello: Some(EncryptedClientHello::Inner),
            preshared_key_offer: Some(PresharedKeyOffer { identities: Vec::new(), binders: Vec::new() }),
            contiguous_extensions: contiguous,
            ..Default::default()
        };
        let ((), cost) = measure(|| {
            let order = extensions.used_extensions_in_encoding_order();
            assert_eq!(order.len(), 5);
            assert_eq!(order[2], ExtensionType::ExtendedMasterSecret);
            assert_eq!(order[3], ExtensionType::EncryptedClientHello);
            assert_eq!(order[4], ExtensionType::PreSharedKey);
            assert!(order[..2].contains(&ExtensionType::EarlyData));
            assert!(order[..2].contains(&ExtensionType::SessionTicket));
            let key = |extension: ExtensionType| low_quality_integer_hash((u32::from(seed) << 16) | u32::from(u16::from(extension)));
            assert!(key(order[0]) <= key(order[1]));
            let mut maximum = ExtensionOrder::default();
            for extension in ClientExtensions::ALL_EXTENSIONS { maximum.push(*extension); }
            assert_eq!(&*maximum, ClientExtensions::ALL_EXTENSIONS);
        });
        assert_eq!(cost.requested, 0);
        assert_eq!(cost.peak, 0);
        assert_eq!(cost.live, 0);
    }
}
