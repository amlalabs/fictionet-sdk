//! TLS 1.3 between the vendored rustls client and server, through a
//! channel the input controls, meets RFC 8446 and the tls-rfc models on
//! every input. See `src/tls.rs`.
#![no_main]
libfuzzer_sys::fuzz_target!(|data: &[u8]| fictionet_fv::tls::run(data));
