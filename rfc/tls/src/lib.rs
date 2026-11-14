//! RFC 8446 in Rust, written from the RFC's text and calling no production
//! code: the rules TLS implementations are judged by.
//!
//! - [`record`]: the protected records of one connection, both ways: keys,
//!   sequence numbers, KeyUpdate, close_notify and fatal alerts (sections
//!   4.6.3, 5.2, 5.3, 6.1, 6.2).
//!
//! They are for the explorer (`fictionet-explore`) to judge the production
//! code by on its own states, and for the fv specifications to judge the
//! records rustls puts on the wire, so neither keeps a second reading of
//! the RFC. Neither uses them yet.

pub mod record;
