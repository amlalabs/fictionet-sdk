//! Retained DNS and ALPN names use only inline storage. The longest legal
//! names are the runtime replay's (`server::server_conn::retention_costs`);
//! here short names take the same paths without unwinding 253 characters.

use super::*;
use crate::common_state::SelectedProtocol;
use crate::counting::{counted_proof, measure};

counted_proof! {
    #[kani::unwind(12)]
    fn retained_names_do_not_allocate() {
        let dns = DnsName::try_from("Ab.example").unwrap();
        let protocol = [19u8; 8];
        let ((), cost) = measure(|| {
            let name = NormalizedServerName::new(&dns);
            assert_eq!(name.as_str(), "ab.example");
            let selected = SelectedProtocol::new(&protocol).unwrap();
            assert_eq!(selected.as_ref(), protocol);
            // Each refusal's error owns no heap; skipping its drop glue keeps
            // CBMC from unwinding every variant of Error.
            for (refused, expected) in [
                (&[0u8; 256][..], crate::InvalidMessage::MessageTooLarge),
                (&[][..], crate::InvalidMessage::InvalidEmptyPayload),
            ] {
                let Err(error) = SelectedProtocol::new(refused) else {
                    panic!("an illegal protocol name was kept");
                };
                assert!(matches!(error, Error::InvalidMessage(found) if found == expected));
                core::mem::forget(error);
            }
        });
        assert_eq!(cost.peak, 0);
        assert_eq!(cost.requested, 0);
        assert_eq!(cost.live, 0);
    }
}
