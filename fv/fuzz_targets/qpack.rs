//! QPACK's encoder and decoder, with any encoder stream, decoder stream and
//! field sections, meet RFC 9204 on every input. See `src/qpack.rs`.
#![no_main]
libfuzzer_sys::fuzz_target!(|data: &[u8]| fictionet_fv::spec::run(
    &fictionet_fv::qpack::Qpack,
    data
));
