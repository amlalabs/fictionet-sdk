#![no_std]

//! The seeded random stream every Fictionet machine draws from: a ChaCha20
//! stream, split by label so each machine gets its own.

#[cfg(feature = "entropy")]
mod entropy;

#[cfg(feature = "entropy")]
pub use entropy::{Label, Stream};
