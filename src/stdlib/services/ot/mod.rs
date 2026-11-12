//! Servers for industrial devices: one request in, one reply out, over the
//! codecs in [`protocols`](fictionet::stdlib::protocols).
//!
//! Each protocol's server is a [`Responder`] over [`Framed`](fictionet::stdlib::layer::Framed),
//! and asks a device trait of its own for what the device holds: its
//! memory, what it says it is, and whether it runs. A device simulation
//! implements the trait once, and a vendor profile fills it in.
//!
//! | Module | Protocol | Device trait |
//! | --- | --- | --- |
//! | [`modbus`] | Modbus/TCP, with read device identification | [`modbus::Device`] |
//! | [`fins`] | Omron FINS over UDP and TCP | [`fins::Controller`] |
//! | [`slmp`] | MELSEC MC protocol, 3E binary frames | [`slmp::Station`] |

pub mod fins;
pub mod modbus;
mod respond;
pub mod slmp;

pub use respond::{Answer, Outcome, Responder};
