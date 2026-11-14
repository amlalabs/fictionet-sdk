//! RFC 9113 in Rust, written from the RFC's text and calling no production
//! code: the rules HTTP/2 implementations are judged by, in three parts.
//!
//! - [`streams`]: what each frame a client sends does to a stream, and
//!   the reactions a server may give (sections 5.1, 5.1.1, 5.1.2, 6, 8).
//! - [`flow`]: flow control and SETTINGS for one direction of DATA
//!   (sections 3.4, 5.4.1, 6.5, 6.9).
//! - [`goaway`]: GOAWAY and what may follow it (sections 4.1, 5.4.1, 6.8).
//!
//! The explorer (`fictionet-explore`) judges the production code by them
//! on its own states, and the fv specifications on the bytes a server
//! writes. Neither keeps a second reading of the RFC.

pub mod flow;
pub mod goaway;
pub mod streams;
