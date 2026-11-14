//! Fictionet's specifications, written as fuzz targets.
//!
//! Each fuzz target in `fuzz_targets/` calls one function here. The
//! function takes any bytes, drives the code it covers with them, and
//! panics when the code does something its specification forbids: the
//! RFC's rule, or a property the TLA+ and Lean models of the area prove.
//! So "this fuzz target halts with status 0 on every input" says that the
//! code meets its specification on every input, and that it never crashes
//! or hangs.
//!
//! A proof of that statement is about the compiled binary: a static
//! riscv64 Linux program, linked against musl, with the vendored smoltcp,
//! rustls and quinn-proto and every other dependency inside it. Theorem's
//! OSS Verify proves such statements in Rocq, against its model of RISC-V
//! and of a Linux process. `cargo xtask fv` builds the same programs here
//! and runs them under QEMU.
//!
//! The rules a fuzz target follows, so that a proof about it means what it
//! says:
//!
//! * A broken property panics. A panic exits with a status no statement
//!   accepts. Nothing here returns -1.
//! * A run depends only on its input: one thread, no clock, no network, no
//!   environment, and random numbers from the input or a fixed seed.
//! * Every count and loop that the input chooses has a bound.

#![forbid(unsafe_op_in_unsafe_fn)]
// A failure reason is a `&'static str` without the `reasons` feature and a
// `String` with it, so code that copies a verdict clones it in both builds.
#![cfg_attr(not(feature = "reasons"), allow(clippy::clone_on_copy))]

#[macro_use]
mod ensure;

pub mod budget;
pub mod checksum;
pub mod dns;
pub mod hpack;
pub mod http1_framing;
pub mod http2;
pub mod http3;
pub mod input;
pub mod ip_reassembly;
pub mod mptcp;
pub mod qpack;
pub mod quic;
pub mod sandbox;
pub mod seed;
pub mod spec;
pub mod ssh;
pub mod tcp_seq;
pub mod tcp_stream;
pub mod tls;
pub mod websocket;

#[cfg(fv_driver)]
mod driver;

/// A fuzz target: the function its `fuzz_targets/<name>.rs` calls, and
/// inputs that reach each of its property checks.
pub struct Target {
    pub name: &'static str,
    pub run: fn(&[u8]),
    pub seeds: fn() -> Vec<Vec<u8>>,
}

/// Every fuzz target, as `fuzz_targets/` and `Cargo.toml` name them.
pub const TARGETS: &[Target] = &[
    Target {
        name: "ssh",
        run: ssh::run,
        seeds: ssh::seeds,
    },
    Target {
        name: "checksum",
        run: checksum::run,
        seeds: checksum::seeds,
    },
    Target {
        name: "http1_framing",
        run: http1_framing::run,
        seeds: http1_framing::seeds,
    },
    Target {
        name: "hpack",
        run: hpack::run,
        seeds: hpack::seeds,
    },
    Target {
        name: "http2",
        run: http2::run,
        seeds: http2::seeds,
    },
    Target {
        name: "tcp_stream",
        run: tcp_stream::run,
        seeds: tcp_stream::seeds,
    },
    Target {
        name: "budget",
        run: budget::run,
        seeds: budget::seeds,
    },
    Target {
        name: "sandbox",
        run: sandbox::run,
        seeds: sandbox::seeds,
    },
    Target {
        name: "tls",
        run: tls::run,
        seeds: tls::seeds,
    },
    Target {
        name: "quic",
        run: quic::run,
        seeds: quic::seeds,
    },
    Target {
        name: "tcp_seq",
        run: tcp_seq::run,
        seeds: tcp_seq::seeds,
    },
    Target {
        name: "ip_reassembly",
        run: ip_reassembly::run,
        seeds: ip_reassembly::seeds,
    },
    Target {
        name: "mptcp",
        run: mptcp::run,
        seeds: mptcp::seeds,
    },
    Target {
        name: "dns",
        run: dns::run,
        seeds: dns::seeds,
    },
    Target {
        name: "websocket",
        run: websocket::run,
        seeds: websocket::seeds,
    },
    Target {
        name: "qpack",
        run: qpack::run,
        seeds: qpack::seeds,
    },
    Target {
        name: "http3",
        run: http3::run,
        seeds: http3::seeds,
    },
];
