#![no_std]
#![allow(
    unsafe_code,
    reason = "the C boundary: every pointer from C is read here, and every call is an exported symbol"
)]
#![deny(clippy::undocumented_unsafe_blocks)]
//! A C API over Fictionet's sockets: [`fictionet_net::Net`] for programs
//! written in C, and for programs ported from lwIP's raw API.
//!
//! The header is `include/fictionet.h`. Each C call is the Rust API's call
//! of the same name (`fnet_listen` is `Net::listen`, `fnet_tcp_recv` is
//! `net.tcp_mut(&s).recv`), with C's types: plain structs, value handles and
//! one error code. The [`porting`] page maps lwIP's calls to these.
//!
//! Every unsafe block in it reads or writes memory C handed in, or calls a
//! function C handed in. It needs no Rust standard library and no global
//! allocator: a network's memory is one block the program hands in, or comes
//! from three functions of the program.
//!
//! # The shape
//!
//! - **Memory.** `fnet_layout(&limits, &size)` says how many octets a
//!   network needs; `fnet_new(memory, size, ..)` makes the network on them
//!   (any alignment). Nothing is allocated, then or later. Or
//!   `fnet_create(&allocator, ..)` takes every block from the program's
//!   `alloc` ([`allocator::CAllocator`]), and a socket's when it opens. A poll
//!   asks only for a TCP connection with many small packets on their way, and
//!   for ICMP messages that wait when their room is full. They go back
//!   through its `free`, those of a socket once it is closed and done, the rest
//!   in `fnet_destroy`.
//! - **Polling.** `fnet_poll(net, &device, now_us, &changed)` takes every
//!   frame the device received and sends every frame owed;
//!   `fnet_poll_delay` says how long the program may sleep. Time is a
//!   signed 64-bit count of microseconds. The device is four callbacks the
//!   network calls only inside `fnet_poll`; no callback is ever stored for
//!   a socket. lwIP's callbacks (`tcp_accept`, `tcp_recv`, `tcp_sent`,
//!   `tcp_err`) become calls made after each poll: `fnet_accept`,
//!   `fnet_tcp_recv`, `fnet_tcp_status`.
//! - **Handles.** `fnet_tcp_listener_t`, `fnet_tcp_stream_t`, `fnet_udp_t`
//!   and `fnet_bootstrap_t` are small structs passed by value, one type per
//!   Rust handle type, so passing a listener where a stream is wanted does
//!   not compile. A handle of a closed socket and a cleared handle are
//!   refused with `FNET_ERR_INVALID_HANDLE`; neither ever reaches another
//!   socket. A handle is a place in its own network's table: using it on
//!   another network is the program's mistake, and nothing checks for it.
//! - **Closing.** Rust's `net.close(handle)` takes the handle; in C,
//!   `fnet_tcp_close(net, &stream)` (and `fnet_tcp_abort`,
//!   `fnet_listener_close`, `fnet_udp_close`, `fnet_bootstrap_close`,
//!   `fnet_start_bootstrap`, `fnet_end_bootstrap`) take a pointer to the
//!   handle and clear it on success, so a second close is refused. A copy
//!   kept elsewhere is refused too.
//! - **Errors.** Every call returns `fnet_err_t`: `FNET_OK` (zero) or a
//!   negative `FNET_ERR_*`, Rust's `Error` variant for variant plus the
//!   boundary's own (`FNET_ERR_NULL`, `FNET_ERR_ARGUMENT`,
//!   `FNET_ERR_MEMORY`, `FNET_ERR_BUSY`). Results come back through
//!   pointers. `fnet_error_message` gives the sentence. A refused call
//!   changes nothing, except where `fictionet.h` says otherwise. A successful
//!   receive or peek into a caller's buffer zeroes the rest of that buffer.
//!   A refusal leaves it untouched.
//! - **In-place buffers.** `fnet_tcp_reserve` / `fnet_tcp_commit`,
//!   `fnet_tcp_peek` / `fnet_tcp_consume`, `fnet_udp_reserve` /
//!   `fnet_udp_commit` and `fnet_udp_peek` / `fnet_udp_consume` give a
//!   pointer into the socket's own buffer. One such buffer is out per
//!   network at a time: until it comes back (the matching second call, or
//!   `fnet_cancel`), every other call on the network, `fnet_poll`
//!   included, gives `FNET_ERR_BUSY`, so nothing moves the octets under
//!   the program.
//!
//! # Safety
//!
//! Every call is `unsafe` in Rust's terms, as all C is. A C program keeps
//! these rules, and the binding checks what it can (null pointers, a
//! pointer that is not a live network, unknown enum values, stale
//! handles):
//!
//! - every pointer is null or valid for its type (and length, where a
//!   length goes with it) for the duration of the call;
//! - a network's memory is used by nothing else, and not moved, from
//!   `fnet_new` or `fnet_create` to `fnet_destroy`, and no copy of its
//!   pointer is used after that;
//! - the functions given to `fnet_create` keep the contract of
//!   [`allocator::CAllocator::new`] until `fnet_destroy`;
//! - calls on one network do not run at the same time (different networks
//!   may be used from different threads);
//! - a pointer `fnet_*_reserve` or `fnet_*_peek` gave is used only
//!   until the call that gives it back.
//!
//! # Building for C
//!
//! The library for C is this crate as a static library, built with
//! `panic = "abort"` and the `fictionet_c_staticlib` configuration, which
//! supplies the panic handler a program without Rust's standard library
//! needs:
//!
//! ```text
//! cargo rustc -p fictionet-c --release --crate-type staticlib \
//!     --config 'profile.release.panic="abort"' -- --cfg fictionet_c_staticlib
//! cc -I crates/fictionet-c/include app.c target/release/libfictionet_c.a \
//!     -Wl,--gc-sections
//! ```
//!
//! For a target with no operating system, add `--target` (for example
//! `thumbv7em-none-eabihf`). The crate's tests build the library this way
//! and link the examples in `examples/` against it.
//!
//! The handler is there because a static library must name one. Should a
//! call panic, the program stops in it, in a spin loop.

pub mod allocator;
mod args;
mod convert;
mod device;
mod error;
mod memory;
mod net;
mod network;
#[doc = include_str!("../docs/porting.md")]
pub mod porting {}
#[cfg(kani)]
mod proofs;
mod state;
mod tcp;
pub mod types;
mod udp;

pub use convert::{
    CUBIC, RENO, UDP_ERROR_ARGUMENTS, UDP_ERROR_ICMP, UDP_ERROR_LOCAL_NETWORK, UDP_ERROR_NO_ROUTE,
    UDP_ERROR_NONE, UDP_ERROR_TOO_LARGE,
};
pub use error::{Code, fnet_error_message};
pub use net::{
    fnet_create, fnet_destroy, fnet_join_multicast, fnet_layout, fnet_leave_multicast, fnet_new,
    fnet_poll, fnet_poll_delay, fnet_remove_default_route, fnet_set_addresses,
    fnet_set_default_route,
};
pub use state::Net;
pub use tcp::{
    fnet_accept, fnet_cancel, fnet_connect, fnet_is_listening, fnet_listen, fnet_listener_close,
    fnet_tcp_abort, fnet_tcp_close, fnet_tcp_commit, fnet_tcp_consume, fnet_tcp_options,
    fnet_tcp_peek, fnet_tcp_peek_slice, fnet_tcp_recv, fnet_tcp_reserve, fnet_tcp_send,
    fnet_tcp_set_options, fnet_tcp_shutdown, fnet_tcp_status,
};
pub use udp::{
    fnet_bind_udp, fnet_bootstrap_close, fnet_bootstrap_recv_from, fnet_bootstrap_send_broadcast,
    fnet_bootstrap_send_to, fnet_end_bootstrap, fnet_start_bootstrap, fnet_udp_close,
    fnet_udp_commit, fnet_udp_consume, fnet_udp_options, fnet_udp_peek, fnet_udp_peek_options,
    fnet_udp_recv_from, fnet_udp_reserve, fnet_udp_send_to, fnet_udp_set_options, fnet_udp_status,
    fnet_udp_take_error,
};

#[cfg(kani)]
extern crate std;

/// A static library for a program without Rust's standard library must
/// name a panic handler. Should a call of this crate panic, the program
/// stops here, in a loop.
#[cfg(fictionet_c_staticlib)]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    loop {
        core::hint::spin_loop();
    }
}
