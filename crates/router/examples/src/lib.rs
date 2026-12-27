//! Programs with a router, each written to be read. The tests of
//! `fictionet-router` run them all.
#![allow(
    clippy::missing_const_for_fn,
    clippy::missing_errors_doc,
    clippy::trailing_empty_array,
    reason = "they are read as programs; one has a `Net` without UDP sockets"
)]

pub mod gateway;
pub mod guests;
pub mod limit;
pub mod machines;
pub mod no_heap;
pub mod server;
pub mod ssh;
pub mod translation;
pub mod two_rules;
