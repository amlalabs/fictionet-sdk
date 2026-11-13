//! QUIC between a vendored quinn-proto server endpoint and client, through
//! datagrams the input controls, meets RFC 9000 and RFC 9001 and the quic
//! models on every input. See `src/quic.rs`.
#![no_main]
libfuzzer_sys::fuzz_target!(|data: &[u8]| fictionet_fv::quic::run(data));
