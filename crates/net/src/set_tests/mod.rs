//! Tests of the socket set behind a [`Net`](crate::Net), on its raw handles
//! and rows. A program reaches neither, so they are in the crate.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

mod accept;
mod addresses;
mod refused_open;
mod rows;
mod udp_close;
mod udp_refused;
