//! IPv4 header checks and IPv4 and IPv6 fragment reassembly agree with
//! RFC 791, RFC 1122, RFC 8200 and RFC 5722 on every input. See
//! `src/ip_reassembly.rs`.
#![no_main]
libfuzzer_sys::fuzz_target!(|data: &[u8]| fictionet_fv::spec::run(
    &fictionet_fv::ip_reassembly::Reassemble,
    data
));
