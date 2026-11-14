//! The HTTP/1 request decoder frames every request as every RFC 9112
//! recipient does, refuses what RFC 9112 has a server refuse, and reads the
//! same requests however its input is split. See `src/http1_framing.rs`.
#![no_main]
libfuzzer_sys::fuzz_target!(|data: &[u8]| fictionet_fv::spec::run(
    &fictionet_fv::http1_framing::Framing,
    data
));
