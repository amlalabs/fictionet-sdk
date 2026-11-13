//! Chain, Switch and the Driver keep every token in one place and in order,
//! and hand over once. See `src/routing.rs`.
#![no_main]
libfuzzer_sys::fuzz_target!(|data: &[u8]| fictionet_fv::spec::run(&fictionet_fv::routing::Routing, data));
