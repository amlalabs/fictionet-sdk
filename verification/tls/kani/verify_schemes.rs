//! Both built-in verifiers borrow their configured ordered schemes.

use super::*;
use crate::counting::{counted_proof, measure};
use crate::verify::ClientCertVerifier;
use crate::webpki::client_verifier::{AnonymousClientPolicy, WebPkiClientVerifier};

counted_proof! {
    #[kani::unwind(20)]
    fn configured_schemes_are_borrowed_without_allocation() {
        let provider = crate::crypto::ring::default_provider();
        let supported = provider.signature_verification_algorithms;
        let expected = supported.supported_schemes();
        let roots = Arc::new(RootCertStore::empty());
        let server = WebPkiServerVerifier::new_without_revocation(roots.clone(), supported);
        let client = WebPkiClientVerifier::new(
            roots,
            Vec::new(),
            Vec::new(),
            RevocationCheckDepth::Chain,
            UnknownStatusPolicy::Allow,
            ExpirationPolicy::Ignore,
            AnonymousClientPolicy::Deny,
            supported,
        );
        let ((), cost) = measure(|| {
            assert_eq!(ServerCertVerifier::supported_verify_schemes(&server), expected);
            assert_eq!(ClientCertVerifier::supported_verify_schemes(&client), expected);
        });
        assert_eq!(cost.peak, 0);
        assert_eq!(cost.requested, 0);
        assert_eq!(cost.live, 0);
        core::mem::forget((provider, expected, server, client));
    }
}
