//! The Internet checksum and its incremental update agree with RFC 1071,
//! the pseudo-headers and RFC 1624 on every input. See `src/checksum.rs`.
#![no_main]
libfuzzer_sys::fuzz_target!(|data: &[u8]| fictionet_fv::checksum::run(data));
