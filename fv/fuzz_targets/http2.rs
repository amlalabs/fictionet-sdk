//! The HTTP/2 server against any client, held to RFC 9113 and RFC 7541.
//! See `src/http2.rs`.
#![no_main]
libfuzzer_sys::fuzz_target!(|data: &[u8]| fictionet_fv::spec::run(
    &fictionet_fv::http2::Http2,
    data
));
