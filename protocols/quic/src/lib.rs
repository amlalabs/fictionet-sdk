#![no_std]
#![allow(
    clippy::cast_possible_truncation,
    reason = "Aeneas emits axioms for integer TryFrom. The varint width and connection ID length fit in u8. Packet number emission extracts the low byte after shifting."
)]

//! QUIC on the wire: the messages, read and written whole, with their
//! fixed-size parts as `fictionet-pz` structs, and no I/O. [`rtt`] is
//! RFC 9002's RTT estimation and probe timers.

#[cfg(test)]
#[macro_use]
extern crate std;

pub mod quic;
pub mod rtt;
