//! HPACK agrees with RFC 7541: integers, strings, the Huffman code, header
//! blocks and the dynamic table, with the encoder's and decoder's tables in
//! step. See `src/hpack.rs`.
#![no_main]
libfuzzer_sys::fuzz_target!(|data: &[u8]| fictionet_fv::spec::run(
    &fictionet_fv::hpack::Hpack,
    data
));
