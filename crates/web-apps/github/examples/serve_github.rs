//! Serve an example on an unused loopback port. Pass a Start JSON file to
//! replace the sample. REST uses /api/v3, GraphQL /api/graphql and raw /raw.

#[path = "serve/http.rs"]
mod http;
use fictionet_web_app_github::GitHub;
use rustls::{
    ServerConfig,
    pki_types::{CertificateDer, PrivateKeyDer, pem::PemObject},
};
use std::{
    error::Error,
    sync::{Arc, Mutex},
};

fn main() -> Result<(), Box<dyn Error>> {
    let input = match std::env::args().nth(1) {
        Some(path) => std::fs::read_to_string(path)?,
        None => include_str!("start.json").into(),
    };
    let site = GitHub::new(serde_json::from_str(&input)?)?;
    let tls = match (std::env::var_os("CERT"), std::env::var_os("KEY")) {
        (Some(cert), Some(key)) => {
            let chain = CertificateDer::pem_file_iter(cert)?.collect::<Result<Vec<_>, _>>()?;
            let key = PrivateKeyDer::from_pem_file(key)?;
            Some(Arc::new(
                ServerConfig::builder()
                    .with_no_client_auth()
                    .with_single_cert(chain, key)?,
            ))
        }
        (None, None) => None,
        _ => return Err("set both CERT and KEY".into()),
    };
    let server = http::Gateway::bind()?;
    let scheme = if tls.is_some() { "https" } else { "http" };
    println!("{scheme}://{}", server.address());
    server.serve(&Mutex::new(site), tls.as_ref())?;
    Ok(())
}
