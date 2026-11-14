//! TCP sequence numbers and segment arrival agree with RFC 9293 and RFC
//! 5961 over the whole 32-bit space on every input. See `src/tcp_seq.rs`.
#![no_main]
libfuzzer_sys::fuzz_target!(|data: &[u8]| fictionet_fv::spec::run(
    &fictionet_fv::tcp_seq::Seq,
    data
));
