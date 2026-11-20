//! A TLS 1.3 server built on the engine's record path, for the reference
//! conformance suites (tlsfuzzer and `BoGo`) that drive a server over TCP.

#[path = "../../benches/support/aead.rs"]
#[allow(
    dead_code,
    reason = "the conformance server uses the configurable ring adapter"
)]
pub mod aead;
pub mod bogo;
pub mod client;
pub mod der;
pub mod keys;
pub mod link;
pub mod server;
pub mod wire;

use fictionet_proto_tls::tls::{Error, Wire, read};

/// Decode exactly one `T` from `bytes`. `Err(Some(_))` is the structure's
/// own refusal; `Err(None)` is a truncated value or bytes after it. Peer
/// input never panics here.
pub fn parse<T: Wire>(bytes: &[u8]) -> Result<T, Option<Error>> {
    match read::<T>(bytes) {
        Ok((value, used)) if used == bytes.len() => Ok(value),
        Ok(_) | Err(Error::Cut) => Err(None),
        Err(error) => Err(Some(error)),
    }
}
