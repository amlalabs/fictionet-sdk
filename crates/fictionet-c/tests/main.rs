//! The C calls, from Rust: every call with good and bad arguments, stale,
//! cleared and invented handles, the buffer rule, and the C examples built
//! with the system's C compiler.

#![allow(unsafe_code, reason = "the tests call the C functions")]

mod suite {
    mod allocator;
    mod c;
    mod common;
    mod ends;
    mod heap;
    mod net;
    mod sizes;
    mod stack;
    mod tcp;
    mod udp;
}
