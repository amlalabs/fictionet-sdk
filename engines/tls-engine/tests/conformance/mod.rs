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

use fictionet_codec::layout::Layout;
use fictionet_codec::{Fed, Parse as _};
use fictionet_core::{Piece, SM as _, Source as _, Time};

/// Decode exactly one `L` from `bytes`. `Err(Some(_))` is the layout's own
/// refusal; `Err(None)` is a truncated value or bytes after it. Peer input
/// never panics here.
pub fn parse<L: Layout<'static>>(bytes: &[u8]) -> Result<L::Value, Option<L::Error>> {
    let mut parser = L::parser();
    let mut input = Piece::new(bytes);
    loop {
        let before = input.len();
        let progress = parser.step(Time(0), &mut input);
        if let Some(part) = parser.next() {
            match part {
                Ok(Fed::Last(value)) => {
                    return if input.is_empty() {
                        Ok(value)
                    } else {
                        Err(None)
                    };
                }
                Ok(_) => continue,
                Err(error) => return Err(Some(error.into())),
            }
        }
        if input.is_empty() || (progress.is_none() && input.len() == before) {
            break;
        }
    }
    if let Err(error) = parser.end() {
        return Err(Some(error.into()));
    }
    match parser.next() {
        Some(Ok(Fed::Last(value))) => Ok(value),
        Some(Err(error)) => Err(Some(error.into())),
        _ => Err(None),
    }
}
