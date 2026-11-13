//! Fictionet's TCP, with a peer the input controls, delivers the peer's
//! bytes and the application's as RFC 9293 and RFC 5961 say. See
//! `src/tcp_stream.rs`.
#![no_main]
libfuzzer_sys::fuzz_target!(|data: &[u8]| fictionet_fv::tcp_stream::run(data));
