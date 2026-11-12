//! The longest valid retained DNS and ALPN names use only inline storage.

use super::*;
use crate::common_state::SelectedProtocol;
use crate::counting::{counted_proof, measure};

counted_proof! {
    #[kani::unwind(256)]
    fn maximum_retained_names_do_not_allocate() {
        let mut bytes = [b'A'; 253];
        bytes[63] = b'.';
        bytes[127] = b'.';
        bytes[191] = b'.';
        let dns = DnsName::try_from(core::str::from_utf8(&bytes).unwrap()).unwrap();
        let protocol: [u8; 255] = kani::any();
        let ((), cost) = measure(|| {
            let name = NormalizedServerName::new(&dns);
            assert_eq!(name.as_str().len(), 253);
            let selected = SelectedProtocol::new(&protocol).unwrap();
            assert_eq!(selected.as_ref(), protocol);
            assert!(matches!(SelectedProtocol::new(&[0; 256]), Err(Error::InvalidMessage(crate::InvalidMessage::MessageTooLarge))));
            assert!(matches!(SelectedProtocol::new(&[]), Err(Error::InvalidMessage(crate::InvalidMessage::InvalidEmptyPayload))));
        });
        assert_eq!(cost.peak, 0);
        assert_eq!(cost.requested, 0);
        assert_eq!(cost.live, 0);
    }
}
