//! Two names with separate certificates, trusted only by this test client.
use rustls::{
    ClientConfig, RootCertStore, ServerConfig, pki_types::PrivatePkcs8KeyDer,
    server::ResolvesServerCertUsingSni, sign::CertifiedKey,
};
use std::sync::Arc;

pub fn configs(first: &str) -> (ServerConfig, ClientConfig, String) {
    let server = ServerConfig::builder();
    let mut keys = ResolvesServerCertUsingSni::new();
    let mut roots = RootCertStore::empty();
    let mut pem = String::new();
    for name in [first, "second.test"] {
        let rcgen::CertifiedKey { cert, signing_key } =
            rcgen::generate_simple_self_signed(vec![name.into()]).unwrap();
        pem.push_str(&cert.pem());
        roots.add(cert.der().clone()).unwrap();
        let key = PrivatePkcs8KeyDer::from(signing_key.serialize_der());
        let pair = CertifiedKey::from_der(
            vec![cert.der().clone()],
            key.into(),
            server.crypto_provider(),
        )
        .unwrap();
        keys.add(name, pair).unwrap();
    }
    let server = server
        .with_no_client_auth()
        .with_cert_resolver(Arc::new(keys));
    let client = ClientConfig::builder()
        .with_root_certificates(roots)
        .with_no_client_auth();
    (server, client, pem)
}
