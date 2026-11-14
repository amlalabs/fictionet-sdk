//! The HTTP/3 server connection, with any client's streams, meets RFC 9114,
//! RFC 9204 section 4.2 and RFC 9218 section 7.2 on every input. See
//! `src/http3.rs`.
#![no_main]
libfuzzer_sys::fuzz_target!(|data: &[u8]| fictionet_fv::spec::run(
    &fictionet_fv::http3::Http3Spec,
    data
));
