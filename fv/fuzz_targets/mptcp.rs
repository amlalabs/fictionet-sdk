//! MPTCP's option codec, data sequence numbers, keys, DSS checksum and
//! data sequence mapping agree with RFC 8684 on every input. See
//! `src/mptcp.rs`.
#![no_main]
libfuzzer_sys::fuzz_target!(|data: &[u8]| fictionet_fv::spec::run(
    &fictionet_fv::mptcp::Mptcp,
    data
));
