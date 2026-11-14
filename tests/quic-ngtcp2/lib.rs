//! The QUIC Interop Runner's cases over QUIC version 2, between the SDK's
//! QUIC layer and ngtcp2, on a simulated link in virtual time.
//!
//! ngtcp2, nghttp3 and OpenSSL come from the system; without them the build
//! script warns and the crate has no tests. This crate has its own
//! test binary, apart from the quiche crate's BoringSSL, since both define
//! the same OpenSSL symbols.

#[cfg(all(test, ngtcp2))]
mod network;

#[cfg(all(test, ngtcp2))]
mod ngtcp2;

#[cfg(all(test, ngtcp2))]
mod sdk;

#[cfg(all(test, ngtcp2))]
mod cases;

#[cfg(all(test, ngtcp2))]
#[path = "../support/quic_listener.rs"]
mod listener_world;
