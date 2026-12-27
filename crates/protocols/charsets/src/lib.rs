#![no_std]

//! Character repertoires and string preparation: which characters each ASN.1 string type
//! holds, and the RFC 4518 preparation that name matching compares under.
//!
//! The specification is the Lean package `rfc/charsets`. Each module here is proved
//! against it in `verification`.

#[cfg(test)]
#[macro_use]
extern crate std;

pub mod repertoire;
