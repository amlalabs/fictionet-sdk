//! RFC 8446 in Rust, written from the RFC's text and calling no production
//! code: the rules TLS implementations are judged by.
//!
//! - [`record`]: the protected records of one connection, both ways: keys,
//!   sequence numbers, KeyUpdate, close_notify and fatal alerts (sections
//!   4.6.3, 5.2, 5.3, 6.1, 6.2).
//!
//! The fv `tls` target judges the records rustls puts on the wire, and
//! takes, by them: it finds each record's key and sequence number by
//! opening it, and these rules say which are allowed, so it keeps no
//! second reading of the RFC.

pub mod record;
