//! Retained client DNS names stay inline and preserve their original case.
//! The 253-byte maximum is the runtime replay's (`client::common::name_costs`);
//! here a short name takes the same path without unwinding 253 characters.

use super::*;
use crate::counting::{counted_proof, measure};

counted_proof! {
    #[kani::unwind(12)]
    fn client_name_is_retained_without_allocating() {
        let mut bytes = *b"Ab.example";
        bytes[0] = if kani::any() { b'A' } else { b'a' };
        let text = core::str::from_utf8(&bytes).unwrap();
        let dns = pki_types::DnsName::try_from(text).unwrap();
        let ((), cost) = measure(|| {
            let retained = ClientName::new(&pki_types::ServerName::DnsName(dns)).unwrap();
            let pki_types::ServerName::DnsName(view) = retained.borrow() else { panic!("expected DNS name"); };
            assert_eq!(view.as_ref(), text);
        });
        assert_eq!(cost.requested, 0);
        assert_eq!(cost.peak, 0);
        assert_eq!(cost.live, 0);
    }
}
